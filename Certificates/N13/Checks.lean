module

public import N13.Base
public import N13.W3
public import N13.F3
public import N13.Pp00
public import N13.Pp01
public import N13.Pp02
public import N13.Pp03
public import N13.Pp04
public import N13.Pp05
public import N13.Pp06
public import N13.Pp07
public import N13.Pp08
public import N13.Pp09
public import N13.Pp10
public import N13.Pp11
public import N13.Pp12
public import N13.Pp13
public import N13.Pp14
public import N13.Pp15
public import N13.Pp16
public import N13.Pp17
public import N13.Pp18
public import N13.Pp19
public import N13.Pp20
public import N13.Pp21
public import N13.Sp00
public import N13.Sp01
public import N13.Sp02
public import N13.Sp03
public import N13.Sp04
public import N13.Sp05
public import N13.Sp06
public import N13.Sp07
public import N13.Sp08
public import N13.Sp09
public import N13.Sp10
public import N13.Sp11
public import N13.Sp12
public import N13.Dp00
public import N13.Dp01
public import N13.Dp02
public import N13.Dp03
public import N13.Dp04
public import N13.Dp05
public import N13.Dp06
public import N13.Y00
public import N13.Y01
public import N13.Y02
public import N13.Y03

/-!
# The digits of the value of the identity at one point, 13 points
-/

@[expose] public section

namespace HE.FP.N13

open CAP.Transport

set_option maxRecDepth 100000
set_option Elab.async false

/-- All digits of the value are at most `625097922287148380313681093755840388629028`. -/
theorem digits_ok : digI 250 625097922287148380313681093755840388629028 14 (tgtS 250 e C.tgt - 24 * C.lam - ((mkInt false pp0N) + (mkInt false pp1N) + (mkInt false pp2N) + (mkInt false pp3N) + (mkInt false pp4N) + (mkInt false pp5N) + (mkInt false pp6N) + (mkInt false pp7N) + (mkInt false pp8N) + (mkInt false pp9N) + (mkInt false pp10N) + (mkInt true pp11N) + (mkInt true pp12N) + (mkInt true pp13N) + (mkInt true pp14N) + (mkInt false pp15N) + (mkInt false pp16N) + (mkInt false pp17N) + (mkInt true pp18N) + (mkInt false pp19N) + (mkInt true pp20N) + (mkInt false pp21N))
    - ((mkInt false sp0N) + (mkInt false sp1N) + (mkInt false sp2N) + (mkInt false sp3N) + (mkInt false sp4N) + (mkInt false sp5N) + (mkInt false sp6N) + (mkInt false sp7N) + (mkInt false sp8N) + (mkInt false sp9N) + (mkInt false sp10N) + (mkInt false sp11N) + (mkInt false sp12N)) - gd (Tab 250 e) * ((mkInt false dp0N) + (mkInt false dp1N) + (mkInt false dp2N) + (mkInt false dp3N) + (mkInt false dp4N) + (mkInt false dp5N) + (mkInt false dp6N))
    - (((C.N - 3) * (C.N - 2) : ℕ) * (8 * W3) + ((mkInt false yp0N) + (mkInt false yp1N) + (mkInt false yp2N) + (mkInt false yp3N)))) = true := by decide +kernel

end HE.FP.N13
