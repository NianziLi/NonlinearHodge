import ComplexFiberBundle.Geometry.HodgeVariation.HodgeProductDifferential

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

namespace Comparison

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e}
    {D : Type*} {plots : Plots D}


namespace Universal

variable [T2Space G] [ConnectedSpace G] {U : Set S}
    (H : D ≃ Part L A U) (plots : Plots D) (p : D → S)

/-- The derivative of the displayed composite is computed in the
actual full source quotient chart and in the center fiber of the
product. The latter tangent is realized inside a de Rham chart. -/
def ProductDerivative : Prop :=
  ∀ (s₀ : S) (T : HolProduct L A s₀) (x : D) (_hx : p x ∈ T.U),
      let r := p x
      ∃ (B : GeometricChart plots) (a : B.D.Pts)
        (R : QuotientChart L (curveCoordinates A)) (b : R.D.Pts)
        (h : (H x).val.val.1 ∈ T.U),
        B.c a = x ∧ chartPoint R b = (T.τ ⟨(H x).val,h⟩).2.val ∧
        (∀ v, v ∈ HolProduct.velocities R s₀ b ↔ FiberVelocity R s₀ b v) ∧
        ∃ (Z : Coord B.D.dim → Coord (A.baseDimension r) × Coord R.D.dim)
          (E : Coord B.D.dim ≃ₗ[ℝ]
            (Coord (A.baseDimension r) × ↥(HolProduct.velocities R s₀ b))),
          Z a.val = (0,b.val) ∧ DifferentiableAt ℝ Z a.val ∧
          (∀ v, fderiv ℝ Z a.val v = ((E v).1,(E v).2.val)) ∧
          ∀ᶠ z in 𝓝 a.val, ∃ (a' : B.D.Pts) (b' : R.D.Pts)
            (ha : (H (B.c a')).val.val.1 ∈ T.U),
            let F := T.τ ⟨(H (B.c a')).val,ha⟩
            a'.val = z ∧ F.2.val = chartPoint R b' ∧
              Z z = ((Common.base A).c r F.1.val,b'.val)

theorem hasProductDerivative
    (genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g)
    (ss : SemisimpleGroup G) (h₀ : ∀ x, (H x).val.val.1 = p x)
    (hS : SmoothInCharts H plots) (hd : ∀ z, ∃ C : GeometricChart plots, z ∈ range C.c) :
    ProductDerivative H plots p := by
  intro s₀ T x hx r
  have hx' : (H x).val.val.1 ∈ T.U := by rw [h₀]; exact hx
  let Fₓ := T.τ ⟨(H x).val,hx'⟩
  obtain ⟨B,a,ha⟩ := hd x
  obtain ⟨R,b,hb⟩ := Fₓ.2.val.property
  have eb : chartPoint R b = Fₓ.2.val := Subtype.ext hb
  have hb₀ : (R.c b).1 = s₀ := by rw [hb];exact Fₓ.2.property
  refine ⟨B,a,R,b,hx',ha,eb,fun v => (fiberVelocity_iff genus ss R b hb₀ v).symm,?_⟩
  have h₁ : (H (B.c a)).val.val.1 = r := (h₀ _).trans (congrArg p ha)
  have h₂ : T.project ⟨(H (B.c a)).val,h₁.symm ▸ hx⟩ = chartPoint R b := by
    have eq : (⟨(H (B.c a)).val,h₁.symm ▸ hx⟩ : Part L A T.U) =
        ⟨(H x).val,hx'⟩ := Subtype.ext (congrArg (fun z => (H z).val) ha)
    exact (congrArg T.project eq).trans eb.symm
  exact HolProduct.compose_differential genus ss H T hS B a R b h₁ hx h₂

end Universal

end Comparison
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
