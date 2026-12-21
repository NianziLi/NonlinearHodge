import NonlinearBKNMorphism.Geometry.Correspondence.SubmersionProjection
import NonlinearBKNMorphism.Geometry.Correspondence.SuspensionMorphism

/-!
# A compact semi-Kähler manifold projecting by a holomorphic submersion

The compact source and the surjectivity of the differential provide
the charts for fiber integration. No local trivialization of the
submersion or of the family of fibers is required. The positive
bivector density also makes sense over a curve before taking a root.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open MeasureTheory Set Coupling.Global
open scoped Manifold ContDiff

private theorem frame_span {E : Type*} [AddCommGroup E] [Module ℝ E] [Module ℂ E]
    [IsScalarTower ℝ ℂ E] {n : ℕ} (b : Module.Basis (Fin n) ℂ E) :
    Submodule.span ℝ (range b ∪ range (fun i => Complex.I • b i)) = ⊤ := by
  apply top_unique
  intro v _
  let M := Submodule.span ℝ (range b ∪ range (fun i => Complex.I • b i))
  change v ∈ M
  rw [← b.sum_repr v]
  apply Submodule.sum_mem
  intro i _
  let z := b.repr v i
  have h : z • b i = z.re • b i + z.im • (Complex.I • b i) := by
    rw [← IsScalarTower.algebraMap_smul ℂ z.re, ← IsScalarTower.algebraMap_smul ℂ z.im]
    change _ = (z.re : ℂ) • b i + (z.im : ℂ) • (Complex.I • b i)
    rw [← mul_smul, ← add_smul, Complex.re_add_im]
  rw [show b.repr v i = z from rfl,h]
  exact M.add_mem (M.smul_mem _ (Submodule.subset_span (Or.inl ⟨i,rfl⟩)))
    (M.smul_mem _ (Submodule.subset_span (Or.inr ⟨i,rfl⟩)))

variable {B V X S : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
    [FiniteDimensional ℂ B] [FiniteDimensional ℝ B] [MeasurableSpace B] [BorelSpace B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    [FiniteDimensional ℂ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [TopologicalSpace X] [ChartedSpace (B × V) X] [IsManifold 𝓘(ℂ,B × V) 1 X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [T2Space X] [CompactSpace X]
    [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [MeasurableSpace S] [BorelSpace S] [T2Space S]
    {f : X → S} {Ω : Subfibrations.TwoForm (B × V) X}

local instance submersionTotalReal : IsManifold 𝓘(ℝ,B × V) ∞ X := Graphs.realBaseSmooth (B × V) X
local instance submersionBaseReal : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

variable (hΩ : Subfibrations.Hermitian (baseComplex (B × V) X) Ω)
    (hn : 0 < Module.finrank ℂ (B × V))
    (closed : ClosedPowerOn Ω (Module.finrank ℂ (B × V) - 1))
    (hf : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,B) ∞ f)
    (surj : Function.Surjective f)
    (onto : ∀ x, Function.Surjective (D (B × V) B f x))
    (complex : ∀ x v, D (B × V) B f x (Complex.I • v) = Complex.I • D (B × V) B f x v)

include hΩ hn closed hf surj onto complex

/-- The pushforward density before taking the positive root. -/
theorem tensor_of_submersion :
    ∃ (σ : Measure S) (A : VolumeAtlas σ (Module.finBasis ℝ B).addHaar),
      A.Regular ∧ A.JacobianLaw ∧ Nonempty (SubmersionTensor A) := by
  let _ : CompactSpace S := isCompact_univ_iff.mp
    ((range_eq_univ.mpr surj) ▸ isCompact_range hf.continuous)
  obtain ⟨σ,_,_,L,hL,_⟩ := VolumeAtlas.exists_subordinate (X := S) (Module.finBasis ℝ B)
    (fun _ => True) (fun _ _ _ h => h) (fun s => ⟨univ,isOpen_univ,mem_univ s,trivial⟩)
  obtain ⟨T,g,hT,fc,hg,inv⟩ := submersion_source hΩ hn closed
  obtain ⟨A,hA,cov⟩ := SubmersionAtlas.refine_base hf onto inv hL
  let P := fun i => Classical.choice (cov i)
  let U := unitaryFrame Ω hΩ
  let e := fun x r => U x r
  let w := fun x r => Complex.I • U x r
  refine ⟨σ,A,hA,SubmersionProjection.jacobian hA,
    ⟨SubmersionProjection.tensor (U := e) (W := w) P hf surj onto (fun x => frame_span (U x))
      (fun x r => complex x (e x r)) hA g hT hg ?_ ?_⟩⟩
  · intro i x hx r
    exact (Graphs.GraphVolume.forward_chart T i x hx _).symm.trans
      (congrArg (D (B × V) (B × V) (T.patch i).chart x) (fc.first i x hx r))
  · intro i x hx r
    exact (Graphs.GraphVolume.forward_chart T i x hx _).symm.trans
      (congrArg (D (B × V) (B × V) (T.patch i).chart x) (fc.second i x hx r))

/-- Remark 5.36 for holomorphic submersions in complex base dimension
at least two. The inverse weighted by the volume density has closed
columns in the chosen real atlas. -/
theorem semiKahler_base_of_submersion (hm : 2 < Module.finrank ℝ B) :
    CompactSpace S ∧ ∃ (σ : Measure S)
      (A : VolumeAtlas σ (Module.finBasis ℝ B).addHaar) (b : S → BaseHermitian B),
      BaseHermitian.BalancedIn b A := by
  obtain ⟨σ,A,hA,_,⟨P⟩⟩ := tensor_of_submersion hΩ hn closed hf surj onto complex
  have hd : 2 < A.dim := by
    simpa only [Module.finrank_eq_card_basis A.basis,Fintype.card_fin] using hm
  exact ⟨isCompact_univ_iff.mp ((range_eq_univ.mpr surj) ▸ isCompact_range hf.continuous),
    σ,A,P.baseMetric_balanced hA hd⟩

omit hf onto complex

/-- The hypotheses can instead be expressed entirely with the complex
manifold differential. -/
theorem semiKahler_base_of_holomorphic_submersion
    (hol : MDifferentiable 𝓘(ℂ,B × V) 𝓘(ℂ,B) f)
    (sub : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,B × V) 𝓘(ℂ,B) f x))
    (hm : 2 < Module.finrank ℝ B) :
    CompactSpace S ∧ ∃ (σ : Measure S)
      (A : VolumeAtlas σ (Module.finBasis ℝ B).addHaar) (b : S → BaseHermitian B),
      BaseHermitian.BalancedIn b A := by
  have hr := Graphs.Suspension.real_smooth hol
  have h (x) := (hr x).mdifferentiableAt (by simp)
  apply semiKahler_base_of_submersion hΩ hn closed hr surj _ _ hm
  · intro x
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
  · exact fun x => (Graphs.Suspension.complex_iff x (h x)).mp (hol x)

end NonlinearBKNMorphism.Bochner
