"""Check selected constants in the paper with integers and fractions.

Uses powers and inequalities symbolically.  In particular there is no
floating point approximation to epsilon and no construction of 2**R.
The structural inequalities used as inputs are not inferred by this code.
"""
from fractions import Fraction as F

def calc():
    d=F(1,2**18)
    # Preliminary consistency checks for a historical, more conservative parameter choice.
    # The paper uses the fast_M and fast_Q values in the second block below.
    M=10**5
    Q=20*M+100
    b=64
    u_exp=2200
    eta=d/4
    tau=eta/1024
    beta=eta/4096
    h=eta/4096
    last_eta_loss=20+17*(b-1)
    last_beta_loss=last_eta_loss+12
    assert last_eta_loss==1091 and last_beta_loss==1103
    assert 512*Q<2**32 and 4096*10**6<2**32
    assert max(2*last_eta_loss+4,last_beta_loss+32)<u_exp
    assert (Q+1)//3>M+3*10**4
    reg=2*(beta+eta)+2*d+F(3,M)+4*d+2*tau+2*beta
    assert reg<F(1,10**4)
    cancelled=9*h/10**6+F(6,10**6)*(3+beta+F(1,10**6))
    assert cancelled<F(1,1000)
    assert F(1005,1998)<F(51,100)
    assert F(1,2) -104*beta/eta-10*tau/eta>F(45,100)
    assert F(1,10)-64*beta/eta-10*(4*h+2*tau+4*beta)/eta>F(4,100)
    t0=beta/(512*Q)
    region=3*(1+d)+4*t0+F(1,10000)+10*(13*d+8*t0+F(2,10000))
    assert region<F(31,10)
    assert 1 + F(1,32)/(1-F(1,2**17))< F(25,24)
    assert F(25,12)*6*F(64,63)<13
    main=(F(13,b)+F(1,128)+F(1,1000))/F(49,100)
    assert main<F(433,1000) and 2*F(45,100)<1
    # R = log_2 H0. K2 = 128/xi and L2 = 100000 R K2.
    A24=20+2*(24-1).bit_length()
    assert A24==30
    xi=100*u_exp
    log_b2=xi+48*A24
    log_kappa=100*log_b2
    R=200*log_kappa
    assert R==20000*(220000+1440)
    B=1000*R
    coeff=100*100*12
    assert coeff==120000
    assert coeff*100000*R<2**100 and xi+7+100<221000
    assert B>=20 and 100*B-18>=8*B*10
    assert 20+3 <= B and 100*B//2>1000*R
    assert 7*B-2>1000*R
    assert 10**8<2**32 and 10**12<2**40
    assert 32+40+300*R<1000*R
    assert F(10,2**7)<F(1,10)
    # Largest relative terms in the support-reduction lemma, worst H.
    H=10**4
    assert 2<H**2 and 22+F(1,H**94)<H
    assert (1+F(3,H**8))*(2+F(1,H**6))<F(9,4)
    assert 22+F(13,H**3)<24 and 44<=H**5
    assert 36*1001<40000 and F(48+2,1000)*3<F(1,2)
    assert 80015*8<10**8
    # Polynomial comparison for the final grid. Coefficients of
    # [2(1-g)(1+2g^8)(1+g/10)^2 - 2 + g]/g, in ascending order.
    t=[F(1)]
    for p in ([2,-2],[1]+[0]*7+[2],[1,F(1,10)],[1,F(1,10)]):
        q=[F(0)]*(len(t)+len(p)-1)
        for j,k in enumerate(t):
            for i,l in enumerate(p):
                q[i+j]+=k*l
        t=q
    assert t[0]==2
    t=t[1:]
    t[0]+=1
    assert t[0]+sum(max(y,0)*F(1,10)**i for i,y in enumerate(t[1:],1))<0
    # Certified upper bounds for the fixed-label corollaries.
    for s,r,answer in ((F(9999,10000),0,F(169316,100000)),
                       (F(1,2),0,F(178770,100000)),
                       (F(1,2),F(1,3),F(195436,100000))):
        w=s/(4-s)
        assert 0<w<F(1,3)
        upper=2*sum(w**(2*i+1)/(2*i+1) for i in range(10))
        upper+=2*w**21/(21*(1-w*w))
        c=2-s*(1-r)+upper+F(1,10**5)
        assert c<answer
        print('ratio_upper',answer,'rational_upper_as_decimal',float(c))
    # The numerical parameters used by the paper. Exact rational upper bounds.
    mu=F(1,2**64)
    fast_M=4096
    fast_Q=16384
    assert (fast_Q+1)//3==5461 and 5461>fast_M+300
    assert 1024*fast_Q<2**32
    assert 4*80014+1<10**6 and 8*80015<10**6
    fast_reg=2*(beta+eta)+6*d+F(3,fast_M)+2*tau+2*beta
    assert fast_reg+F(1,10**9)<F(8,10000)
    t_a=F(1,128)
    phys=3*(1+d)+4*t_a+F(1,100)+10*(13*d+8*t_a+F(2,100))
    assert phys+F(1,10**9)<F(387,100)
    assert 2+2*d+2*t_a+F(1,100)+F(1,10**9)<F(11,5)
    assert 300*(61+F(1,100))<19000
    assert 62+10**6*(62+F(1,100))<7*10**7
    weak=F(1,2**200)
    assert 19200*mu+24*weak+24*(7*10**7*mu)/t_a<=22*10**10*mu
    fast_price=3*fast_Q*(weak+22*10**10*mu)
    assert fast_price<F(6,10000)
    assert 15*(weak+500*mu)<F(1,10**6)
    assert 15*(weak+500*mu)+fast_price+20*weak<F(1,1000)
    top=((F(13,b)+F(1,128)+F(1,1000))*(1+62*mu)+F(1,1000))/F(49,100)
    assert top<F(44,100)
    assert top+100*mu+3*weak<F(45,100)
    log2_eps=coeff * 10**5 * R * (1<<64)
    assert 10**38<log2_eps<10**39
    print('fast_register_bound',fast_reg)
    print('fast_two_cut_lift_before_tiny_errors',phys)
    print('fast_price_mass',fast_price)
    print('fast_nonexposed_price_fraction_bound',top)
    print('fast_log2_inverse_epsilon',log2_eps)
    print('R',R)
    print('loss_budget',reg)
    print('top_fraction_bound_before_remainders',main)
    print('scale_checks=passed')

if __name__=='__main__':
    calc()

