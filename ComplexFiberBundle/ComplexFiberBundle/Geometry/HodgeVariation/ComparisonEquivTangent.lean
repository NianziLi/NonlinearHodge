import ComplexFiberBundle.Geometry.HodgeVariation.ChartGraphEquivalence
import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonTangent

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

theorem comparison_equiv_tangent (hp : ChartFibration r p M) (hq : ChartFibration s q N)
    (hφ : ComplexBase.Hol M N φ)
    (e : X ≃ {z : Y × U // q z.1 = φ z.2}) (he : ∀ z, (e z).val.2 = p z)
    (hH : VerticalRead r s p (fun z => (e z).val.1))
    (hG : ∀ (T : Parameter) (b : T.Pts → {z : Y × U // q z.1 = φ z.2}),
      Saturated s T (fun t => (b t).val.1) → M.plots T (fun t => (b t).val.2) →
      Saturated r T (e.symm ∘ b))
    (A : GeometricChart r) (C : GeometricChart s) (x : A.D.Pts) (y : C.D.Pts)
    (hxy : (e (A.c x)).val.1 = C.c y) :
    ∃ (P : Coord A.D.dim → Coord (M.dim (p (A.c x))))
      (Q : Coord C.D.dim → Coord (N.dim (q (C.c y)))),
      ProjectionAt p M A x P ∧ ProjectionAt q N C y Q ∧
      ∃ J : Coord A.D.dim → Coord C.D.dim, J x.val = y.val ∧ AnalyticAt ℂ J x.val ∧
      (∀ᶠ z in 𝓝 x.val, J z ∈ C.D.region ∧ coord C y (J z) = (e (coord A x z)).val.1) ∧
      (∀ v, fderiv ℂ Q y.val (fderiv ℂ J x.val v) =
        fderiv ℂ (Twist M N φ (p (A.c x)) (q (C.c y))) (P x.val) (fderiv ℂ P x.val v)) ∧
      ∃ D : LinearMap.ker (fderiv ℂ P x.val).toLinearMap ≃ₗ[ℂ]
            LinearMap.ker (fderiv ℂ Q y.val).toLinearMap,
        ∀ v, (D v).val = fderiv ℂ J x.val v.val := by
    let G (b : Y) (u : U) := if h : q b = φ u then e.symm ⟨(b,u),h⟩ else A.c x
    have hv (z : X) : q (e z).val.1 = φ (p z) := by
      rw [← he]; exact (e z).property
    have hi : PairInverse p q φ (fun z => (e z).val.1) G := by
      refine ⟨hv,?_,?_⟩
      · intro z
        rw [show G (e z).val.1 (p z) = e.symm ⟨((e z).val.1,p z),hv z⟩
          from dite_eq_left (hv z)]
        exact e.symm_apply_eq.mpr (Subtype.ext (Prod.ext rfl (he z).symm))
      · intro b u h
        have hg : e (G b u) = ⟨(b,u),h⟩ := by
          rw [show G b u = e.symm ⟨(b,u),h⟩ from dite_eq_left h,e.apply_symm_apply]
        rw [← he,hg]; exact ⟨rfl,rfl⟩
    obtain ⟨P,hP⟩ := chart_projection hp.stable hp.base hp.sections A x
    obtain ⟨Q,hQ⟩ := chart_projection hq.stable hq.base hq.sections C y
    refine ⟨P,Q,hP,hQ,comparison_tangent hp.stable hq.stable hP hQ hφ hi hH ?_ hxy⟩
    intro D b u hb hu hbu
    let g := fun z => (⟨(b z,u z),hbu z⟩ : {z : Y × U // q z.1 = φ z.2})
    rw [show (fun z => G (b z) (u z)) = e.symm ∘ g from funext fun z => dite_eq_left (hbu z)]
    exact hG D g hb hu
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Unramified
end
