import ComplexFiberBundle.Geometry.HodgeVariation.ChartProjectionData

noncomputable section
open Set Filter
open scoped Topology Classical ContDiff
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Unramified
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {X Y U B : Type*} [TopologicalSpace U] [TopologicalSpace B]
    {r : Plots X} {s : Plots Y} {M : ComplexBase U} {N : ComplexBase B}
    {p : X → U} {q : Y → B} {φ : U → B} {H : X → Y} {G : Y → U → X}

variable {A : GeometricChart r} {C : GeometricChart s} {x : A.D.Pts} {y : C.D.Pts}
    {P : Coord A.D.dim → Coord (M.dim (p (A.c x)))}
    {Q : Coord C.D.dim → Coord (N.dim (q (C.c y)))}


def VerticalRead (r : Plots X) (s : Plots Y) (p : X → U) (H : X → Y) : Prop :=
  ∀ (T : Parameter) (a : T.Pts → X) (u : U), Saturated r T a →
    (∀ t, p (a t) = u) → Saturated s T (H ∘ a)

def GraphRead (r : Plots X) (s : Plots Y) (M : ComplexBase U)
    (q : Y → B) (φ : U → B) (G : Y → U → X) : Prop :=
  ∀ (T : Parameter) (b : T.Pts → Y) (a : T.Pts → U),
    Saturated s T b → M.plots T a → (∀ t, q (b t) = φ (a t)) →
    Saturated r T (fun t => G (b t) (a t))

theorem vertical_ambient (hs : ParamStable s) (hp : ProjectionAt p M A x P)
    (hH : VerticalRead r s p H) (hxy : H (A.c x) = C.c y) :
    ∃ K : Coord A.D.dim → Coord C.D.dim,
      K x.val = y.val ∧ AnalyticAt ℂ K x.val ∧
      ∀ᶠ z in 𝓝 x.val, P z = P x.val →
        K z ∈ C.D.region ∧ coord C y (K z) = H (coord A x z) := by
  have hv : (H ∘ coord A x) x.val = C.c y := by rw [Function.comp_apply,coord_self,hxy]
  have hd := hp.1.sub (analyticAt_const (v := P x.val))
  have hu : ∀ᶠ z in 𝓝 x.val, z ∈ A.D.region ∧ (P z = P x.val ↔ p (coord A x z) = p (A.c x)) :=
    (A.openD.eventually_mem x.property).and hp.level
  obtain ⟨K,hK,dK,eK⟩ := level_lift hs C y (H ∘ coord A x) hv hd (sub_self _) hu
    (fun T w hw hm he => hH T (coord A x ∘ w) (p (A.c x))
      (chart_param A x hw (fun t => (hm t).1))
      (fun t => (hm t).2.mp (sub_eq_zero.mp (he t))))
  exact ⟨K,hK,dK,eK.mono fun _ h he => h (sub_eq_zero.mpr he)⟩

theorem graph_ambient (hr : ParamStable r)
    (hp : ProjectionAt p M A x P) (hq : ProjectionAt q N C y Q)
    (hφ : ComplexBase.Hol M N φ) (h : q (C.c y) = φ (p (A.c x)))
    (hg : GraphRead r s M q φ G) (hc : G (C.c y) (p (A.c x)) = A.c x) :
    let e := M.c (p (A.c x))
    let f := Twist M N φ (p (A.c x)) (q (C.c y))
    ∃ L : Coord C.D.dim × Coord (M.dim (p (A.c x))) → Coord A.D.dim,
      L (y.val,P x.val) = x.val ∧ AnalyticAt ℂ L (y.val,P x.val) ∧
      ∀ᶠ z in 𝓝 (y.val,P x.val), Q z.1 = f z.2 →
        L z ∈ A.D.region ∧ coord A x (L z) = G (coord C y z.1) (e.symm z.2) ∧
        q (coord C y z.1) = φ (e.symm z.2) ∧ z.2 ∈ e.target := by
  intro e f
  let d := N.c (q (C.c y))
  let E := Coord C.D.dim × Coord (M.dim (p (A.c x)))
  let a : E := (y.val,P x.val)
  let v (z : E) := G (coord C y z.1) (e.symm z.2)
  let F (z : E) := Q z.1 - f z.2
  obtain ⟨df,he,hc',hv⟩ := twist_data hp hq hφ h
  have vv : v a = A.c x := by
    change G (coord C y y.val) (e.symm (P x.val)) = _
    rw [coord_self,hc',hc]
  have a₁ : AnalyticAt ℂ Q a.1 := hq.1
  have a₂ : AnalyticAt ℂ f a.2 := df
  have aa : AnalyticAt ℂ F a :=
    (a₁.comp (analyticAt_fst (p := a))).sub (a₂.comp (analyticAt_snd (p := a)))
  have hL : ∀ᶠ z : E in 𝓝 a, z.1 ∈ C.D.region ∧ z.2 ∈ e.target ∧
      (F z = 0 → q (coord C y z.1) = φ (e.symm z.2)) := by
    filter_upwards [(continuous_fst.continuousAt (x := a)).eventually hq.near,
      (continuous_snd.continuousAt (x := a)).eventually hv] with z h₁ h₂
    exact ⟨h₁.1,h₂.1,fun eq => d.injOn h₁.2.1 h₂.2 (h₁.2.2.symm.trans (sub_eq_zero.mp eq))⟩
  obtain ⟨L,h₀,dl,eq⟩ := level_lift hr A x v vv aa (sub_eq_zero.mpr he) hL (by
    intro T w hw hm he
    obtain ⟨hf,hs⟩ := param_pair hw
    exact hg T _ _ (chart_param C y hf (fun t => (hm t).1))
      (param_base (M := M) _ hs (fun t => (hm t).2.1)) (fun t => (hm t).2.2 (he t)))
  refine ⟨L,h₀,dl,?_⟩
  filter_upwards [eq,hL] with z hz hz'
  intro hh
  have he' : F z = 0 := sub_eq_zero.mpr hh
  exact ⟨(hz he').1,(hz he').2,hz'.2.2 he',hz'.2.1⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Unramified
end
