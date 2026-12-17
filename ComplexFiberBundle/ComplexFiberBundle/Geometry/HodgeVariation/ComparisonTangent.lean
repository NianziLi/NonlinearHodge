import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonGraphPlots
import Batteries.Tactic.OpenPrivate
open NzLean.VariationNonabelianHodgeStructure
open private verticalInverseLaw from
  ComplexFiberBundle.Geometry.HodgeVariation.FiberwiseHolomorphicComparison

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

theorem comparison_tangent (hr : ParamStable r) (hs : ParamStable s)
    (hp : ProjectionAt p M A x P) (hq : ProjectionAt q N C y Q)
    (hφ : ComplexBase.Hol M N φ) (hh : PairInverse p q φ H G)
    (hH : VerticalRead r s p H) (hG : GraphRead r s M q φ G) (hxy : H (A.c x) = C.c y) :
    ∃ J : Coord A.D.dim → Coord C.D.dim, J x.val = y.val ∧ AnalyticAt ℂ J x.val ∧
      (∀ᶠ z in 𝓝 x.val, J z ∈ C.D.region ∧ coord C y (J z) = H (coord A x z)) ∧
      (∀ v, fderiv ℂ Q y.val (fderiv ℂ J x.val v) =
        fderiv ℂ (Twist M N φ (p (A.c x)) (q (C.c y))) (P x.val) (fderiv ℂ P x.val v)) ∧
      ∃ D : LinearMap.ker (fderiv ℂ P x.val).toLinearMap ≃ₗ[ℂ]
            LinearMap.ker (fderiv ℂ Q y.val).toLinearMap,
        ∀ v, (D v).val = fderiv ℂ J x.val v.val := by
  have cy : q (C.c y) = φ (p (A.c x)) := by rw [← hxy,hh.projects]
  have cg : G (C.c y) (p (A.c x)) = A.c x := by rw [← hxy,hh.left]
  let e := M.c (p (A.c x))
  let f := Twist M N φ (p (A.c x)) (q (C.c y))
  obtain ⟨df,he,hc,_⟩ := twist_data hp hq hφ cy
  obtain ⟨K,k₀,dk,hk'⟩ := comparison_germ hr hs hp hq hφ hh hH hG hxy
  have hk : ∀ᶠ z in 𝓝 x.val, P z = P x.val →
      K z ∈ C.D.region ∧ coord C y (K z) = H (coord A x z) := hk'.mono fun _ h _ => h
  obtain ⟨L,l₀,dl,hl⟩ := graph_ambient hr hp hq hφ cy hG cg
  have tl : Tendsto L (𝓝 (y.val,P x.val)) (𝓝 x.val) := by
    simpa only [ContinuousAt,l₀] using dl.continuousAt
  have tk : Tendsto K (𝓝 x.val) (𝓝 y.val) := by rw [← k₀]; exact dk.continuousAt
  have projects : ∀ᶠ z in 𝓝 (y.val,P x.val), Q z.1 = f z.2 → P (L z) = z.2 := by
    filter_upwards [hl,tl.eventually hp.near] with z hz ht
    intro h
    obtain ⟨_,eq,eq',ht'⟩ := hz h
    change coord A x (L z) = _ at eq
    rw [ht.2.2,eq,(hh.right _ _ eq').2]
    exact e.right_inv ht'
  have ti : Tendsto (fun z => (K z,P x.val)) (𝓝 x.val) (𝓝 (y.val,P x.val)) :=
    tk.prodMk_nhds tendsto_const_nhds
  have left : ∀ᶠ z in 𝓝 x.val, P z = P x.val →
      L (K z,P x.val) = z ∧ Q (K z) = Q y.val := by
    filter_upwards [hk,hp.near,hp.level,tk.eventually hq.level,ti.eventually hl]
      with z h₁ h₂ h₃ h₄ h₅
    intro h
    have kv := (h₁ h).2
    have hv := h₃.mp h
    have qk : Q (K z) = Q y.val := h₄.mpr (by rw [kv,hh.projects,hv,cy])
    obtain ⟨hm,hb,_,_⟩ := h₅ (qk.trans he)
    refine ⟨coord_unique hm h₂.1 (x := x) ?_,qk⟩
    exact hb.trans (by
      change G (coord C y (K z)) (e.symm (P x.val)) = _
      rw [kv,hc,← hv,hh.left])
  have tj : Tendsto (fun z => (z,P x.val)) (𝓝 y.val) (𝓝 (y.val,P x.val)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have right : ∀ᶠ z in 𝓝 y.val, Q z = Q y.val → K (L (z,P x.val)) = z := by
    filter_upwards [tj.eventually hl,tj.eventually projects,(tl.comp tj).eventually hk,
      hq.near] with z h₁ h₂ h₃ h₄
    intro h
    obtain ⟨_,hb,hb',_⟩ := h₁ (h.trans he)
    obtain ⟨hm,hk'⟩ := h₃ (h₂ (h.trans he))
    exact coord_unique hm h₄.1 (x := y) (hk'.trans
      ((congrArg H hb).trans (hh.right _ _ hb').1))
  let J := fun z => L (z,P x.val)
  have dj : DifferentiableAt ℂ J y.val :=
    dl.differentiableAt.comp y.val (f := fun z => (z,P x.val))
      (differentiableAt_id.prodMk (differentiableAt_const _))
  have pr : Q ∘ K =ᶠ[𝓝 x.val] f ∘ P := by
    filter_upwards [hk',hp.near,tk.eventually hq.near] with z hz h₁ h₂
    rw [Function.comp_apply,Function.comp_apply,h₂.2.2,hz.2,hh.projects,h₁.2.2]
    change _ = N.c _ (φ (e.symm (e _)))
    rw [e.left_inv h₁.2.1]
  have hq₁ : HasFDerivAt Q (fderiv ℂ Q y.val) (K x.val) := by
    rw [k₀]; exact hq.1.differentiableAt.hasFDerivAt
  have eq := (hq₁.comp x.val dk.differentiableAt.hasFDerivAt).unique
    ((df.differentiableAt.hasFDerivAt.comp x.val hp.1.differentiableAt.hasFDerivAt).congr_of_eventuallyEq pr)
  have vl := verticalInverseLaw (K := J) k₀ hp.1.contDiffAt hp.2.1 dk.differentiableAt dj
    hq.1.differentiableAt left
  have vr := verticalInverseLaw (H := J) (K := K) (show J y.val = x.val from l₀)
    hq.1.contDiffAt hq.2.1 dj dk.differentiableAt hp.1.differentiableAt
    (show ∀ᶠ z in 𝓝 y.val, Q z = Q y.val → K (J z) = z ∧ P (J z) = P x.val from by
      filter_upwards [right,tj.eventually projects] with z h₁ h₂
      exact fun h => ⟨h₁ h,h₂ (h.trans he)⟩)
  refine ⟨K,k₀,dk,hk',fun v => congrArg (fun T => T v) eq,?_⟩
  exact ⟨{
    toFun := fun v => ⟨fderiv ℂ K x.val v.val,(vl v.val v.property).2⟩
    invFun := fun v => ⟨fderiv ℂ J y.val v.val,(vr v.val v.property).2⟩
    left_inv := fun v => Subtype.ext (vl v.val v.property).1
    right_inv := fun v => Subtype.ext (vr v.val v.property).1
    map_add' := fun u v => Subtype.ext (map_add (fderiv ℂ K x.val) u.val v.val)
    map_smul' := fun a v => Subtype.ext (map_smul (fderiv ℂ K x.val) a v.val) },
    fun _ => rfl⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Unramified
end
