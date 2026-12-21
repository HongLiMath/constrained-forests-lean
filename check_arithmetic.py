"""Exact symbolic side conditions for Theorem 1. Run with python -B check_arithmetic.py."""
from fractions import Fraction as F
from pathlib import Path
import argparse
import sys
import z3 as s

args = argparse.ArgumentParser()
args.add_argument("--dump", type=Path, help="write standalone SMT-LIB queries")
args = args.parse_args()
if args.dump:
    args.dump.mkdir(exist_ok=True, parents=True)
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

def q(n, d=1):
    r = F(n, d)
    return s.RealVal(f"{r.numerator}/{r.denominator}")

def power(x, n):
    """Use only polynomial multiplication in the standalone SMT-LIB."""
    value = x
    for _ in range(1, n):
        value = value * x
    return value

checked = []
def prove(tag, premises, claim, logic="QF_LRA"):
    solver=s.SolverFor(logic)
    solver.set(timeout=40000)
    solver.add(*premises)
    # Disallow success by accidental inconsistency of this local interface.
    result=solver.check()
    if result!=s.sat:
        raise RuntimeError(f"{tag} has no checked feasible premises: {result}")
    solver.add(s.Not(claim))
    if args.dump:
        (args.dump/(tag+".smt2")).write_text(
            "(set-logic QF_NRA)\n"+solver.to_smt2(), encoding="ascii")
    verdict=solver.check()
    if verdict==s.sat:
        raise RuntimeError(f"{tag} refuted by {solver.model()}")
    if verdict!=s.unsat:
        raise RuntimeError(f"{tag}: {solver.reason_unknown()}")
    checked.append(tag)
    print(f"{tag:<35} premises SAT   negated goal UNSAT",flush=True)

def numerical_schedule():
    u=F(1,2**2200)
    mu=F(1,2**64)
    d=F(1,2**18)
    eta=[d/(4*2**(17*j)) for j in range(64)]
    beta=[a/4096 for a in eta]
    tau=[a/1024 for a in eta]
    # Rounding up tiny errors always makes the tested upper bounds weaker.
    tiny=F(1,2**200)
    if not (u<tiny and beta[-1]==F(1,2**1103) and eta[-1]==F(1,2**1091)):
        raise ValueError("scale")
    for a,t,c in zip(eta,tau,beta):
        if not (a*a/10>u and c/10**6>u and c/(1024*16384)>u and
                2*(c+a)+6*d+F(3,4096)+2*t+2*c+10**4*u<F(8,10000)):
            raise ValueError("threshold")
    exponent=120000*10**5*20000*(220000+1440)*2**64
    if not (10**38<exponent<10**39):
        raise ValueError("dyadic exponent")
    print("log2(1/epsilon) =",exponent)
    print("64 threshold schedules checked by exact rational arithmetic")
    return u,mu,tiny

u,mu,tiny=numerical_schedule()
W,W0,Y,Fmin,pre,H,J,D,B,bu=s.Reals("W W0 Y Fmin pre H J D B B_over_u")
setup=[W>0,W0>0,(1-62*q(mu))*W<=W0,W0<=(1+62*q(mu))*W,
       Fmin<=(1+q(tiny))*W,pre>=0,H>=0,pre+H<=q(tiny)*W,
       B==pre+W0+J-Fmin,J>=0,B>=0,B==q(u)*bu]
# In (86) the coefficient of B/u is u^(-39). Here we replace it
# by the smaller 2^2500 and use u^45 <= tiny.
potential=[D>=-2*(2**2200)*W,
           D+(2**2500)*bu<=q(tiny)*W+q(8,10000)*W0]
fixed=[D<=q(1,1000)*W0,bu<=q(tiny)*W,B<=q(tiny)*W,J<=100*q(mu)*W]
prove("01_tree_control",setup+potential,s.And(*fixed))

L,R,S,C,P,X,Z=s.Reals("binary regional signed_credit exceptions top_served other zero_root")
outside=[s.Real(f"outside_{j}") for j in range(64)]
off=s.Sum(outside)/64
table=[W0<=D+L+R+S+C+P+X+Z+(W0-off),
       L<=q(13,64)*W0+q(tiny)*W,
       R<=W0/128+q(6,10000)*W,
       S<=bu,C<=q(1,10**6)*W,P<=q(tiny)*W,
       X<=q(51,100)*off+q(tiny)*W,Z<=B]
base=setup+fixed+table
avg=q(49,100)*off<=(q(13,64)+q(1,128)+q(1,1000))*W0+W/1000
prove("02_price_table",base,avg)
prove("03_mean_strict",setup+[avg],off<q(44,100)*W)
prove("04_find_threshold",[W>0,off<q(44,100)*W],
      s.Or(*[x<q(44,100)*W for x in outside]))
price=s.Real("outside_price")
prove("05_partial_forest",setup+fixed+[price<q(44,100)*W,Y<=price+J+pre+2*H],
      Y<q(45,100)*W)
prove("06_no_failed_strip",[W>0,Y>=0,W<=(2+110*q(tiny))*Y],s.Not(Y<q(45,100)*W))
# Use the raw constraints again, rather than obtaining the last estimate
# by giving the solver the bound on the mean.
prove("07_joint_64_price_bound",setup+potential+table+
      [Y<=x+J+pre+2*H for x in outside],Y<q(45,100)*W)

g,E,lam,N,inv=s.Reals("g epsilon0 lambda N invN")
r,K,K0,C0,A0,G,ex,slack,duration=s.Reals("r K K0 C0 A0 growth excess slack duration")
local=[K>0,C0>=0,C0<=K0,K0==2*G-2*duration,duration>=0,
       0<lam,lam<=q(1,10),g==power(lam,6),0<=r,r<=2-lam,
       ex>=0,slack>=0,K-C0==(2-r)*duration+ex+slack+(1-r/2)*(K0-C0)]
prove("08_nonnegative_potential",local,C0<=K,"QF_NRA")
prove("09_local_near_equality",local+[K-C0<g*K],
      s.And(G>0,K<=3*G,duration<=3*power(lam,5)*G,ex+slack<=3*power(lam,6)*G,
            K0-C0<=6*power(lam,5)*G,2*G-C0<=12*power(lam,5)*G),"QF_NRA")

v,step,drift,loss,d0,m=s.Reals("v step drift loss d0 m")
av,sat,b,eta=s.Reals("av capped rhs eta")
prove("10_capped_row_margin",[eta>0,b-sat>=1,
      (1+eta)*(av-sat)<b-sat],(1+eta)*(b-av)>=eta,"QF_NRA")
prove("11_projection_progress",[m>0,d0>0,16*m*step==d0,
       drift>=d0,loss<=16*m,v<=-2*step*drift+step*step*loss],
       16*m*v<=-(d0*d0),"QF_NRA")

p,a,k=s.Reals("p aggregate_surcharge next_potential")
prove("12_expansion_telescope",[0<=g,g<=q(1,10),p>=0,k>=0,
      C0<=(1-g)*(p-k),A0<=(1-g)*k-a],C0+a+A0<=(1-g)*p,"QF_NRA")
scale=[0<g,g<=q(1,10),0<E,E<=g*g,N>=2,inv*N==1]
prove("13_small_GW",scale+[N*g*g<1],2*inv>E,"QF_NRA")
prove("14_large_grid",scale+[N*g*g>=1],power(inv,4)<=power(g,8),"QF_NRA")
prove("15_final_polynomial",[g>0,g<=q(1,10)],
      2*(1-g)*(1+2*power(g,8))*power(1+g/10,2)<=2-g,"QF_NRA")
opt,cost,budget,frac,cap=s.Reals("opt cost budget frac cap")
prove("16_ratio_composition",[opt>=0,0<g,g<=q(1,10),0<E,E<=g*g,
      budget<=(1+g/10)*opt,frac<=(1+g/10)*budget,
      cap<=2*(1+2*power(g,8))*frac,cost<=(1-g)*cap],
      cost<=(2-E)*opt,"QF_NRA")
print(len(checked),"symbolic implications verified with Z3",s.get_version_string())
print("Scope: arithmetic consequences. The existence of the graph constructions is a separate obligation.")

