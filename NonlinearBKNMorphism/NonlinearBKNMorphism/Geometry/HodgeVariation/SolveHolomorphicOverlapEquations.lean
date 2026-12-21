import NonlinearBKNMorphism.Geometry.HodgeVariation.MovingTripleIdentity
import NonlinearBKNMorphism.Cohomology.Dolbeault.DolbeaultKernelCriterion
import NonlinearBKNMorphism.Geometry.PeriodMaps.MovingCechOperator

noncomputable section
open Filter Topology Set Metric MeasureTheory
open scoped ContDiff Convolution
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.CauchyTransform
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix


open scoped NNReal




variable {W E V : Type*}
  [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  {B ι : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [FiniteDimensional ℂ B] [Fintype ι] {J : ι → Type*} [∀ i, Fintype (J i)]
  {κ : Type*}

/-- Solve the nonlinear matching equations for a finite collection
of holomorphic charts. The vertical derivative is required to be
injective and to cover the central tangent cocycles. The actual
triple identities are nonlinear and are only required as germs,
separately for each point of each triple overlap. -/
theorem solve_overlap
    {F : W × Unknown ι B → E} {w : W} {x : Unknown ι B}
    (hf : AnalyticAt ℂ F (w,x)) (h₀ : F (w,x) = 0)
    (P : ∀ i, J i → Piece E)
    (hu : ∀ i z, z ∈ Disk → ∑ j, (P i j).χ z = 1)
    (K : Unknown ι B →L[ℂ] E) (hc : IsCompactOperator K)
    (he : ∀ (u : Unknown ι B) i j z, z ∈ Disk → z ∈ tsupport (P i j).χ →
      (P i j).data z (vertical F w x u + K u) = eval z (u.1 i))
    (hi : Function.Injective (vertical F w x))
    (C : κ → Triple V F (w,x))
    (hs : ∀ v, (∀ k, (C k).Closed v) → ∃ u, vertical F w x u = v) :
    ∃ s : W → Unknown ι B, s w = x ∧ AnalyticAt ℂ s w ∧
      (∀ᶠ t in 𝓝 w, F (t,s t) = 0) ∧
      ∀ᶠ z in 𝓝 (w,x), F z = 0 ↔ s z.1 = z.2 := by
  have ht := (overlap_estimate P hu (vertical F w x) K hc he).1
  choose Q hQ hQ' hQ'' using fun k => (C k).compatibility h₀
  exact constrained_implicit hf h₀ hi ht Q hQ hQ'
    (fun v hv => hs v fun k => (hQ'' k v).mp (hv k))

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
