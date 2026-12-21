import NonlinearBKNMorphism.Geometry.Subfibrations.LeviCutoff
import NonlinearBKNMorphism.Geometry.Subfibrations.SheetPatching
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The Kähler form across the ramification locus

Li–Sheng, Lemma 5.3. A locally semi-finite holomorphic map to a Kähler
manifold admits a Kähler form upstairs dominating the pullback. We use
a holomorphic coordinate at each point of a finite fiber, normalized
to have norm at most one. The quartic cutoff estimate controls its
negative contribution uniformly in the base directions.
-/

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff

namespace NonlinearBKNMorphism.Subfibrations

open Ramification

variable {B D E S T : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedSpace ℂ D] [IsScalarTower ℝ ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [TopologicalSpace S] [ChartedSpace B S]
    [TopologicalSpace T] [ChartedSpace D T] {p : T → S}

theorem pseudoHolomorphic_of_smooth
    (hp : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,B) ∞ p) (hr : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,B) ∞ p) :
    PseudoHolomorphic (complexJ D T) (complexJ B S) p := fun x v =>
  complexJ_mfderiv ((hp x).mdifferentiableAt (by simp)) ((hr x).mdifferentiableAt (by simp)) v

variable [FiniteDimensional ℝ B] [IsManifold 𝓘(ℝ,B) ∞ S] [IsManifold 𝓘(ℂ,B) ∞ S]
    [IsManifold 𝓘(ℝ,D) ∞ T] [IsManifold 𝓘(ℂ,D) ∞ T] [T2Space T]
    {Ω : TwoForm B S}

theorem correction_in_chart (e : D ≃L[ℂ] E)
    (hp : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,B) ∞ p) (hr : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,B) ∞ p)
    (hΩ : Hermitian (complexJ B S) Ω) (hc : Continuous (diagonal (complexJ B S) Ω))
    (hn : ∀ z, 0 ≤ diagonal (complexJ D T) (pullTwo D p Ω) z)
    (U : Set S) (ho : IsOpen U) (c : Sheets p U) (hf : FiniteOnSheet c)
    (s : S) (hs : s ∈ U) :
    ∃ V : Set S, IsOpen V ∧ s ∈ V ∧
      ∀ r : S → ℝ, ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,ℝ) ∞ r → HasCompactSupport r →
      tsupport r ⊆ V → (∀ y, 0 ≤ r y) → (∀ y, r y ≤ 1) →
      ∃ F, Correction (complexJ D T) (pullTwo D p Ω) p r c.val F := by
  obtain ⟨V, op, mem, _, ⟨a⟩⟩ := sheet_extension e hr.continuous ho c hf s hs
  let W := V ∩ (chartAt B s).source
  have ow : IsOpen W := op.inter (chartAt B s).open_source
  have sub : p ⁻¹' W ⊆ p ⁻¹' V := preimage_mono inter_subset_left
  refine ⟨W, ow, ⟨mem, mem_chart_source B s⟩, ?_⟩
  intro r hsm hk hsub hpos hone
  obtain ⟨_, h₁, h₂, h₃, hv, b, hb, est⟩ := ddc_cutoff hp hr hsm ow hk hsub s
    inter_subset_right (a.hol.mono sub) (a.smooth.mono sub)
    (fun x hx => a.bounded x (sub hx)) hΩ hc
  refine ⟨_, scale_correction ⟨h₁,h₂,h₃⟩ hv hone hpos hn hb ?_⟩
  intro z hz
  have l := sub_le_iff_le_add.mp (est _ hz z.2)
  refine ⟨le_trans (by positivity) l, ?_⟩
  intro hx ha hne
  have inj := a.inj z.1 ⟨hx, sub (hsub hz)⟩
  have hnv : (show E from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) a.h z.1 z.2) ≠ 0 :=
    (map_ne_zero_iff _ inj).2 hne
  exact lt_of_lt_of_le (mul_pos (mul_pos two_pos (pow_pos ha 4))
    (pow_pos (norm_pos_iff.mpr hnv) 2)) l

/-- The construction needs neither a bound on the number of sheets
nor a common radius for separating all their fibers. -/
theorem dominating_kahler [FiniteDimensional ℂ D] [T2Space S] [SigmaCompactSpace S]
    (hf : LocallySemiFinite p) (hp : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,B) ∞ p)
    (hr : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,B) ∞ p)
    (hΩ : Hermitian (complexJ B S) Ω) (hcl : ClosedTwo Ω)
    (hc : Continuous (diagonal (complexJ B S) Ω)) :
    ∃ Z : TwoForm D T, Hermitian (complexJ D T) Z ∧ ClosedTwo Z ∧
      ∀ z, diagonal (complexJ D T) (pullTwo D p Ω) z ≤ diagonal (complexJ D T) Z z := by
  have hj := pseudoHolomorphic_of_smooth hp hr
  have base : Regular (complexJ D T) (pullTwo D p Ω) :=
    ⟨SmoothTwo.pull hr hΩ.1, ClosedTwo.pull hr hcl, TypeEleven.pull hj hΩ.2.1⟩
  have nonneg (z) : 0 ≤ diagonal (complexJ D T) (pullTwo D p Ω) z := by
    rw [diagonal_pull hj, Function.comp_apply]
    generalize tangentMap 𝓘(ℝ,D) 𝓘(ℝ,B) p z = u
    by_cases hu : u.2 = 0
    · unfold diagonal
      rw [hu, map_zero]
      apply le_of_eq
      symm
      exact (Ω u.1).map_coord_zero (0 : Fin 2) rfl
    exact (hΩ.2.2 u hu).le
  let A := EuclideanSpace ℂ (Fin (Module.finrank ℂ D))
  let e : D ≃L[ℂ] A :=
    (LinearEquiv.ofFinrankEq D A (by simp [A])).toContinuousLinearEquiv
  obtain ⟨F, hF⟩ := global_correction hr.continuous hf
    (correction_in_chart e hp hr hΩ hc nonneg)
  exact finish hF base nonneg

end NonlinearBKNMorphism.Subfibrations
