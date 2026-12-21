import NonlinearBKNMorphism.Geometry.Correspondence.SubmersionBase
import NonlinearBKNMorphism.Geometry.Correspondence.SubmersionPower
import NonlinearBKNMorphism.Geometry.Correspondence.HermitianExistence

/-!
# Semi-Kählerness descends along a surjective holomorphic submersion

Remark 5.36 of Li–Sheng. Closedness is stated with the exterior
derivative of the penultimate power on every smooth plot, on both
sides of the map. The proof constructs the base metric from the
fiber integral in dimension at least two. In lower dimensions the
zeroth power suffices.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner
open MeasureTheory Set Coupling.Global
open scoped Manifold ContDiff

variable {B V X S : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
    [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    [FiniteDimensional ℂ V]
    [TopologicalSpace X] [ChartedSpace (B × V) X] [IsManifold 𝓘(ℂ,B × V) 1 X]
    [SecondCountableTopology X] [T2Space X] [CompactSpace X]
    [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [T2Space S]
    {f : X → S} {Ω : Subfibrations.TwoForm (B × V) X}

theorem semiKahler_image
    (hol : MDifferentiable 𝓘(ℂ,B × V) 𝓘(ℂ,B) f)
    (surj : Function.Surjective f)
    (sub : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,B × V) 𝓘(ℂ,B) f x))
    (hΩ : Subfibrations.Hermitian (baseComplex (B × V) X) Ω)
    (closed : ClosedPowerOn Ω (Module.finrank ℂ (B × V) - 1)) :
    CompactSpace S ∧ ∃ η : Subfibrations.TwoForm B S,
      Subfibrations.Hermitian (baseComplex B S) η ∧
      ClosedPowerOn η (Module.finrank ℂ B - 1) := by
  have compact : CompactSpace S := isCompact_univ_iff.mp
    ((range_eq_univ.mpr surj) ▸ isCompact_range hol.continuous)
  refine ⟨compact, ?_⟩
  rcases le_or_gt (Module.finrank ℂ B) 1 with hd | hd
  · exact exists_curve_semiKahler B S hd
  have : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
  have : FiniteDimensional ℝ V := Module.Finite.trans (R := ℝ) ℂ V
  have := Graphs.realBaseSmooth B S
  have := Graphs.realBaseSmooth (B × V) X
  let _ := borel B
  let _ : BorelSpace B := ⟨rfl⟩
  let _ := borel V
  let _ : BorelSpace V := ⟨rfl⟩
  let _ := borel S
  let _ : BorelSpace S := ⟨rfl⟩
  let _ := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  have hn : 0 < Module.finrank ℂ (B × V) := by
    rw [Module.finrank_prod]
    omega
  have hr := Graphs.Suspension.real_smooth hol
  have h (x) := (hr x).mdifferentiableAt (by simp)
  have onto (x) : Function.Surjective (D (B × V) B f x) := by
    let p := chartAt (B × V) x x
    let g := chartAt B (f x) ∘ f ∘ (chartAt (B × V) x).symm
    have hd : DifferentiableWithinAt ℂ g (range (id : B × V → B × V)) p :=
      (hol x).differentiableWithinAt_writtenInExtChartAt
    rw [range_id,differentiableWithinAt_univ] at hd
    intro b
    obtain ⟨v,hv⟩ := sub x b
    refine ⟨v,?_⟩
    unfold D mfderiv
    unfold mfderiv at hv
    rw [ite_eq_left (h x)]
    rw [ite_eq_left (hol x)] at hv
    change fderivWithin ℝ g (range (id : B × V → B × V)) p (show B × V from v) = b
    change fderivWithin ℂ g (range (id : B × V → B × V)) p (show B × V from v) = b at hv
    rw [range_id,fderivWithin_univ,(hd.hasFDerivAt.restrictScalars ℝ).fderiv]
    rw [range_id,fderivWithin_univ] at hv
    exact hv
  obtain ⟨σ,A,hA,_,⟨P⟩⟩ := tensor_of_submersion hΩ hn closed hr surj onto
    (fun x => (Graphs.Suspension.complex_iff x (h x)).mp (hol x))
  have hm : 2 < A.dim := by
    have e := Module.finrank_eq_card_basis A.basis
    rw [Fintype.card_fin] at e
    have er := Module.finrank_mul_finrank ℝ ℂ B
    rw [Complex.finrank_real_complex] at er
    omega
  exact ⟨_,P.hermitian hm hA,P.closed_power hm hA⟩

end NonlinearBKNMorphism.Bochner
