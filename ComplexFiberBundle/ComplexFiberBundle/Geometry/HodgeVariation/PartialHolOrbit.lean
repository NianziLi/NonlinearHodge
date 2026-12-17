import ComplexFiberBundle.Geometry.HodgeVariation.PartialHolCenter
import ComplexFiberBundle.Geometry.HodgeVariation.OrbitInvariantDerivative

noncomputable section
open Set Filter
open scoped Topology
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.CompactJet

variable {P Q : Parameter} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Each point may use its own Hilbert coordinates, invariant test and
orbit paths. The resulting partial function has a single holomorphic
representative around every point of its domain. -/
theorem partialHol_of_orbit_derivatives (hP : IsOpen P.region)
    {a : P.Pts → Option V} (E : P.Pts → Type*)
    [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
    (ha : ∀ (x : P.Pts) (c : V), a x = some c →
      ∃ (Y : Coord P.dim → E x) (s : Set (E x)) (f : E x → V),
        DifferentiableAt ℝ Y x.val ∧ Y x.val = 0 ∧
        (∀ᶠ t in 𝓝 x.val, Y t ∈ s) ∧ DifferentiableWithinAt ℂ f s 0 ∧
        (∀ᶠ y in 𝓝 x, a y = some (f (Y y.val))) ∧
        ∀ v, ∃ γ : ℝ → E x, γ 0 = 0 ∧ DifferentiableAt ℝ γ 0 ∧
          (∀ᶠ t in 𝓝 0, γ t ∈ s ∧ f (γ t) = f 0) ∧
          fderiv ℝ γ 0 1 =
            Complex.I • fderiv ℝ Y x.val v - fderiv ℝ Y x.val (Complex.I • v)) :
    PartialHol P a ∧
      ∀ (Q : Parameter) (k : Q.Pts → P.Pts), ParamHol Q P k →
        PartialHol Q (fun y => a (k y)) := by
  have hp : PartialHol P a := by
    apply partialHol_of_center_derivatives hP
    intro x c hx
    obtain ⟨Y,s,f,hy,h₀,hs,hf,he,horb⟩ := ha x c hx
    exact ⟨f ∘ Y,invariant_derivative hy h₀ hs hf.hasFDerivWithinAt horb,he⟩
  exact ⟨hp,fun _ _ hk => hp.precomp hk⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.CompactJet
end
