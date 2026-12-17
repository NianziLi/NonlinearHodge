import ComplexFiberBundle.Geometry.GaugeTheory.HitchinGaugeTransitions
import Mathlib.Geometry.Manifold.VectorBundle.SmoothSection
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Gluing adjoint gauges as smooth vector-bundle sections -/

noncomputable section

open Bundle Set Filter
open scoped Manifold Topology ContDiff

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

variable {E H B F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace B] [ChartedSpace H B]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (I : ModelWithCorners ℝ E H) (V : B → Type*)
  [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

/-- Compatible smooth coordinates on frame domains determine a unique
smooth section of the original vector bundle. -/
theorem existsUnique_smoothSection_of_frames {ι : Type*}
    (e : ι → Trivialization F (π F V)) [∀ i, MemTrivializationAtlas (e i)]
    (covers : ∀ x : B, ∃ i, x ∈ (e i).baseSet)
    (coordinates : ι → B → F)
    (regular : ∀ i, ContMDiffOn I 𝓘(ℝ,F) ∞ (coordinates i) (e i).baseSet)
    (overlap : ∀ i j x, x ∈ (e i).baseSet ∩ (e j).baseSet →
      (e i).coordChangeL ℝ (e j) x (coordinates i x) = coordinates j x) :
    ∃! s : ContMDiffSection I F ∞ V,
      ∀ i x, x ∈ (e i).baseSet → (e i (TotalSpace.mk' F x (s x))).2 = coordinates i x := by
  let i₀ (x : B) := Classical.choose (covers x)
  have hi₀ (x : B) : x ∈ (e (i₀ x)).baseSet := Classical.choose_spec (covers x)
  let s : ∀ x, V x := fun x => (e (i₀ x)).symm x (coordinates (i₀ x) x)
  have local_eq (i : ι) (x : B) (hx : x ∈ (e i).baseSet) :
      (e i (TotalSpace.mk' F x (s x))).2 = coordinates i x :=
    ((e (i₀ x)).coordChangeL_apply (e i) ⟨hi₀ x,hx⟩ _).symm.trans (overlap _ _ x ⟨hi₀ x,hx⟩)
  have smooth : ContMDiff I (I.prod 𝓘(ℝ,F)) ∞ (fun x => TotalSpace.mk' F x (s x)) := by
    intro x
    let i := i₀ x
    have hx : x ∈ (e i).baseSet := hi₀ x
    have hsrc : TotalSpace.mk' F x (s x) ∈ (e i).source :=
      (e i).mem_source.mpr hx
    refine ((e i).contMDiffAt_iff (f := fun y : B => TotalSpace.mk' F y (s y))
      (x₀ := x) hsrc).mpr ⟨contMDiffAt_id, ?_⟩
    have near : ∀ᶠ y in 𝓝 x, y ∈ (e i).baseSet := (e i).open_baseSet.mem_nhds hx
    exact ((regular i x hx).contMDiffAt near).congr_of_eventuallyEq
      (near.mono fun y hy => local_eq i y hy)
  refine ⟨⟨s,smooth⟩,local_eq,?_⟩
  intro t ht
  apply DFunLike.ext
  intro x
  have e₀ := ht (i₀ x) x (hi₀ x)
  have h₀ := (e (i₀ x)).symm_apply_apply_mk (hi₀ x) (t x)
  rw [e₀] at h₀
  exact h₀.symm

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]

/-- Local matrix representatives that lie in the embedded adjoint fiber
and transform by the frame conjugacies glue to one native smooth section. -/
theorem existsUnique_adjointSection_of_matrix_frames {ι : Type*}
    (e : ι → Trivialization F (π F V)) [∀ i, MemTrivializationAtlas (e i)]
    (covers : ∀ x : B, ∃ i, x ∈ (e i).baseSet)
    (embed : ι → F →L[ℝ] A) (injective : ∀ i, Function.Injective (embed i))
    (frame : ι → ι → B → Aˣ)
    (frameLaw : ∀ i j x, x ∈ (e i).baseSet ∩ (e j).baseSet → ∀ y,
      embed j ((e i).coordChangeL ℝ (e j) x y) =
        (frame i j x : A) * embed i y * (↑(frame i j x)⁻¹ : A))
    (value : ι → B → A)
    (rangeCondition : ∀ i x, x ∈ (e i).baseSet → value i x ∈ range (embed i))
    (smooth : ∀ i, ContMDiffOn I 𝓘(ℝ,A) ∞ (value i) (e i).baseSet)
    (conjugates : ∀ i j x, x ∈ (e i).baseSet ∩ (e j).baseSet →
      value j x = (frame i j x : A) * value i x * (↑(frame i j x)⁻¹ : A)) :
    ∃! s : ContMDiffSection I F ∞ V,
      ∀ i x, x ∈ (e i).baseSet → embed i (e i (TotalSpace.mk' F x (s x))).2 = value i x := by
  have leftInverse (i : ι) :
      ∃ L : A →L[ℝ] F, Function.LeftInverse L (embed i) := by
    obtain ⟨L,hL⟩ := (embed i).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (injective i))
    exact ⟨L.toContinuousLinearMap,fun y => DFunLike.congr_fun hL y⟩
  let recover (i : ι) := Classical.choose (leftInverse i)
  have recovers (i : ι) : Function.LeftInverse (recover i) (embed i) :=
    Classical.choose_spec (leftInverse i)
  let coordinates (i : ι) (x : B) := recover i (value i x)
  have embed_eq (i : ι) (x : B) (hx : x ∈ (e i).baseSet) : embed i (coordinates i x) = value i x := by
    obtain ⟨y,hy⟩ := rangeCondition i x hx
    change embed i (recover i (value i x)) = value i x
    rw [← hy, recovers i y]
  have regular (i : ι) : ContMDiffOn I 𝓘(ℝ,F) ∞ (coordinates i) (e i).baseSet :=
    (recover i).contMDiff.comp_contMDiffOn (smooth i)
  have overlap (i j : ι) (x : B) (hx : x ∈ (e i).baseSet ∩ (e j).baseSet) :
      (e i).coordChangeL ℝ (e j) x (coordinates i x) = coordinates j x := by
    apply injective j
    rw [frameLaw i j x hx,embed_eq i x hx.1,embed_eq j x hx.2,conjugates i j x hx]
  obtain ⟨s,hs,unique⟩ := existsUnique_smoothSection_of_frames I V e covers coordinates regular overlap
  refine ⟨s,fun i x hx => (congrArg (embed i) (hs i x hx)).trans (embed_eq i x hx),?_⟩
  intro t ht
  apply unique
  intro i x hx
  exact injective i ((ht i x hx).trans (embed_eq i x hx).symm)

end NonlinearHodge.PaperGeometry.RelativeHolonomy
