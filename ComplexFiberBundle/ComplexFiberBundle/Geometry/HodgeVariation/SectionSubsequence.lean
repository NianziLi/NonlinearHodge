import ComplexFiberBundle.Geometry.HodgeVariation.LpSectionTransition
import ComplexFiberBundle.Geometry.HodgeVariation.FlatSectionLimits
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicBaseChange
noncomputable section
open Set Filter LieAlgebra MeasureTheory
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι L : Type*} [TopologicalSpace X]
    [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {j : CurveAtlas X ι} {J : AdjointFrames j L} {P : HiggsData J}



open LinearizedHodge RotateSemiharmonicLift.HiggsData


/-- Refine one subsequence finitely many times. Each property must
be stable under further extraction. -/
theorem refine_sequence {ι : Type*} [Fintype ι]
    (P : ι → (ℕ → ℕ) → Prop)
    (hc : ∀ a (σ τ : ℕ → ℕ), P a σ → StrictMono τ → P a (σ ∘ τ))
    (hp : ∀ a (σ : ℕ → ℕ), StrictMono σ → ∃ τ : ℕ → ℕ, StrictMono τ ∧ P a (σ ∘ τ)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ a, P a σ := by
  classical
  have h (S : Finset ι) : ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ a ∈ S, P a σ := by
    induction S using Finset.induction_on with
    | empty => exact ⟨id,strictMono_id,by simp⟩
    | @insert a S _ ih =>
      obtain ⟨σ,hσ,hS⟩ := ih
      obtain ⟨τ,hτ,hp'⟩ := hp a σ hσ
      refine ⟨σ ∘ τ,hσ.comp hτ,?_⟩
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl|hb
      · exact hp'
      exact hc b σ τ (hS b hb) hτ
  obtain ⟨σ,hσ,hp'⟩ := h Finset.univ
  exact ⟨σ,hσ,fun a => hp' a (Finset.mem_univ _)⟩

theorem finite_section_selection (s : ℕ → Sec J) {k : ℕ} (i : Fin k → ι) (W : Fin k → Set ℂ)
    (h : ∀ a l, ∀ σ : ℕ → ℕ, StrictMono σ → ∃ (τ : ℕ → ℕ) (g : ℂ → ℂ),
      StrictMono τ ∧ (∀ z ∈ W a, DifferentiableAt ℂ g z) ∧
      Tendsto (fun n => lpNorm (fun z => (Module.finBasis ℂ L).coord l
        ((s (σ (τ n))).val (i a) z) - g z) 2 (volume.restrict (W a))) atTop (𝓝 0)) :
    ∃ (σ : ℕ → ℕ) (g : Fin k → ℂ → L), StrictMono σ ∧
      (∀ a z, z ∈ W a → HolAt (g a) z) ∧
      ∀ a l, Tendsto (fun n => lpNorm (fun z => (Module.finBasis ℂ L).coord l
        ((s (σ n)).val (i a) z - g a z)) 2 (volume.restrict (W a))) atTop (𝓝 0) := by
  let e := Module.finBasis ℂ L
  let P := fun (p : Fin k × Fin (Module.finrank ℂ L)) (σ : ℕ → ℕ) =>
    ∃ g : ℂ → ℂ, (∀ z ∈ W p.1, DifferentiableAt ℂ g z) ∧
      Tendsto (fun n => lpNorm (fun z => e.coord p.2
        ((s (σ n)).val (i p.1) z) - g z) 2 (volume.restrict (W p.1))) atTop (𝓝 0)
  have hc (a) (σ τ) (hp : P a σ) (ht : StrictMono τ) : P a (σ ∘ τ) := by
    obtain ⟨g,hg,hd⟩ := hp
    exact ⟨g,hg,hd.comp ht.tendsto_atTop⟩
  have hp (a) (σ : ℕ → ℕ) (hs : StrictMono σ) : ∃ τ : ℕ → ℕ, StrictMono τ ∧ P a (σ ∘ τ) := by
    obtain ⟨τ,g,ht,hg,hd⟩ := h a.1 a.2 σ hs
    exact ⟨τ,ht,g,hg,hd⟩
  obtain ⟨σ,hσ,hs⟩ := refine_sequence P hc hp
  unfold P at hs
  choose G hG hL using hs
  let g := fun a z => ∑ l, G (a,l) z • e l
  refine ⟨σ,g,hσ,?_,?_⟩
  · intro a z hz l
    simp only [g,map_sum,map_smul,smul_eq_mul]
    exact DifferentiableAt.fun_sum (fun r _ => (hG (a,r) z hz).mul_const _)
  · have he (a : Fin k) (r) (z : ℂ) : e.coord r (g a z) = G (a,r) z := by
      simp [g,map_sum,Module.Basis.coord_apply,Finsupp.single_apply]
    intro a l
    change Tendsto (fun n => lpNorm (fun z => e.coord l
      ((s (σ n)).val (i a) z - g a z)) 2 (volume.restrict (W a))) atTop (𝓝 0)
    simp only [map_sub,he]
    exact hL (a,l)

open PlanarDolbeault

lemma flat_subtract (s t : Sec J) (h : s - t ∈ flatSections P)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target)
    {d : L} (hs : DbarAt (s.val i) z d) :
    DbarAt (t.val i) z d ∧ ⁅higgsPart P i z,t.val i z⁆ = ⁅higgsPart P i z,s.val i z⁆ := by
  obtain ⟨hd,hb⟩ := h i z hz
  change DbarAt (fun w => s.val i w - t.val i w) z 0 at hd
  change ⁅higgsPart P i z,s.val i z - t.val i z⁆ = 0 at hb
  rw [lie_sub,sub_eq_zero] at hb
  exact ⟨by simpa only [sub_sub_cancel,sub_zero] using barMinus hs hd,hb.symm⟩

lemma observation_scale {f g : ℕ → ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K)
    (φ : ℕ → ℕ) (c : ℕ → ℂ) (hc : Tendsto (fun n => ‖c n‖) atTop (𝓝 0))
    {C : ℝ} (hb : ∀ n, lpNorm (f n) 2 (volume.restrict K) ≤ C)
    (he : ∀ n z, z ∈ K → g n z = c n • f (φ n) z) :
    Tendsto (fun n => lpNorm (g n) 2 (volume.restrict K)) atTop (𝓝 0) := by
  have h (n : ℕ) : lpNorm (g n) 2 (volume.restrict K) ≤ ‖c n‖ * C := by
    have hg : g n =ᵐ[volume.restrict K] c n • f (φ n) :=
      (ae_restrict_mem hK.measurableSet).mono fun z hz => he n z hz
    rw [← toReal_eLpNorm,eLpNorm_congr_ae hg,toReal_eLpNorm,lpNorm_const_smul]
    exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  have h₀ : Tendsto (fun n => ‖c n‖ * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using hc.mul_const C
  exact squeeze_zero (fun _ => lpNorm_nonneg) h h₀

theorem decay_of_observations (P : HiggsData J) (s u : ℕ → Sec J) (a : ℕ → Bar J)
    (ha : ∀ n i z, z ∈ (j.e i).target → DbarAt ((s n).val i) z ((a n).val i z))
    (φ : ℕ → ℕ) (c : ℕ → ℂ) (hc : Tendsto (fun n => ‖c n‖) atTop (𝓝 0))
    (hu : ∀ n, c n • s (φ n) - u n ∈ flatSections P)
    (i : ι) (K : Set ℂ) (hK : IsCompact K) (hi : K ⊆ (j.e i).target)
    (l : L →ₗ[ℂ] ℂ) {C : ℝ}
    (hb : ∀ n, lpNorm (fun z => l ((a n).val i z)) 2 (volume.restrict K) ≤ C ∧
      lpNorm (fun z => l ⁅higgsPart P i z,(s n).val i z⁆) 2 (volume.restrict K) ≤ C) :
    Tendsto (fun n => lpNorm (dbar (fun z => l ((u n).val i z))) 2 (volume.restrict K))
      atTop (𝓝 0) ∧
    Tendsto (fun n => lpNorm (fun z => l ⁅higgsPart P i z,(u n).val i z⁆)
      2 (volume.restrict K)) atTop (𝓝 0) := by
  have hv (n : ℕ) (z : ℂ) (hz : z ∈ K) :=
    flat_subtract _ _ (hu n) i z (hi hz) (DbarAt.scale (ha (φ n) i z (hi hz)) (c n))
  constructor
  · refine observation_scale hK φ c hc (fun n => (hb n).1) ?_
    intro n z hz
    obtain ⟨D,hD,hI⟩ := (hv n z hz).1 l
    unfold dbar
    rw [hD.fderiv,hI,map_smul]
    simp only [smul_eq_mul]
    rw [← mul_assoc Complex.I Complex.I, Complex.I_mul_I]
    ring
  · refine observation_scale hK φ c hc (fun n => (hb n).2) ?_
    intro n z hz
    rw [(hv n z hz).2]
    change l ⁅higgsPart P i z,c n • (s (φ n)).val i z⁆ = _
    rw [lie_smul,map_smul]

variable {k : ℕ} (i : Fin k → ι) (W : Fin k → Set ℂ)

def sectionMass (s : Sec J) : ℝ :=
  ∑ a, ∑ l, lpNorm (fun z => (Module.finBasis ℂ L).coord l (s.val (i a) z))
    2 (volume.restrict (W a))

theorem mass_scale (c : ℂ) (s : Sec J) : sectionMass i W (c • s) = ‖c‖ * sectionMass i W s := by
  unfold sectionMass
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  let e := Module.finBasis ℂ L
  change lpNorm (fun z => e.coord l (c • s.val (i a) z)) 2 (volume.restrict (W a)) = _
  simp only [map_smul]
  exact lpNorm_const_smul c (fun z => e.coord l (s.val (i a) z)) _

theorem mass_entry (s : Sec J) (a : Fin k) (l : Fin (Module.finrank ℂ L)) :
    lpNorm (fun z => (Module.finBasis ℂ L).coord l (s.val (i a) z))
      2 (volume.restrict (W a)) ≤ sectionMass i W s := by
  let N := fun a l => lpNorm (fun z => (Module.finBasis ℂ L).coord l (s.val (i a) z))
    2 (volume.restrict (W a))
  calc
    _ ≤ ∑ r, N a r := Finset.single_le_sum (f := N a) (fun _ _ => lpNorm_nonneg)
      (Finset.mem_univ l)
    _ ≤ ∑ b, ∑ r, N b r := Finset.single_le_sum (f := fun b => ∑ r, N b r)
      (fun _ _ => Finset.sum_nonneg fun _ _ => lpNorm_nonneg) (Finset.mem_univ a)

theorem mass_converges (s : ℕ → Sec J) (t : Sec J)
    {k : ℕ} (i : Fin k → ι) (W D : Fin k → Set ℂ)
    (hd : ∀ a, IsCompact (D a)) (hw : ∀ a, IsCompact (W a)) (hW : ∀ a, W a ⊆ D a)
    (hi : ∀ a, D a ⊆ (j.e (i a)).target)
    (g : Fin k → ℂ → L)
    (hg : ∀ a, ∀ l : L →ₗ[ℂ] ℂ, ContinuousOn (fun z => l (g a z)) (D a))
    (he : ∀ a, ∀ z ∈ W a, t.val (i a) z = g a z)
    (hc : ∀ a l, Tendsto (fun n => lpNorm (fun z => (Module.finBasis ℂ L).coord l
      ((s n).val (i a) z - g a z)) 2 (volume.restrict (D a))) atTop (𝓝 0)) :
    Tendsto (fun n => sectionMass i W (s n - t)) atTop (𝓝 0) := by
  let e := Module.finBasis ℂ L
  have hs (a) (l) : Tendsto (fun n => lpNorm (fun z => e.coord l
      ((s n - t).val (i a) z)) 2 (volume.restrict (W a))) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => lpNorm_nonneg) ?_ (hc a l)
    intro n
    let f := fun z => e.coord l ((s n).val (i a) z - g a z)
    have hf : ContinuousOn f (D a) := by
      simp only [f,map_sub]
      refine ContinuousOn.sub ?_ (hg a _)
      exact fun z hz => ((s n).property.2.1 _ z (hi a hz) _).continuousAt.continuousWithinAt
    have he' : (fun z => e.coord l ((s n - t).val (i a) z)) =ᵐ[volume.restrict (W a)] f := by
      filter_upwards [ae_restrict_mem (hw a).measurableSet] with z hz
      change e.coord l ((s n).val (i a) z - t.val (i a) z) = _
      rw [he a z hz]
    rw [← toReal_eLpNorm,eLpNorm_congr_ae he',toReal_eLpNorm]
    exact lp_subset (lp_compact (hd a) hf) (hW a)
  have H := tendsto_finsetSum Finset.univ fun a _ =>
    tendsto_finsetSum Finset.univ fun l _ => hs a l
  simpa only [sectionMass,e,Finset.sum_const_zero] using H

theorem mass_limit_kernel (P : HiggsData J) (s : ℕ → Sec J)
    {k : ℕ} (i : Fin k → ι) (W D : Fin k → Set ℂ)
    (hd : ∀ a, IsCompact (D a)) (hw : ∀ a, IsCompact (W a)) (hW : ∀ a, W a ⊆ interior (D a))
    (hi : ∀ a, D a ⊆ (j.e (i a)).target)
    (hcov : ∀ x : X, ∃ a, x ∈ (j.e (i a)).source ∧ j.e (i a) x ∈ interior (W a))
    (g : Fin k → ℂ → L) (hg : ∀ a z, z ∈ D a → HolAt (g a) z)
    (hc : ∀ a l, Tendsto (fun n => lpNorm (fun z => (Module.finBasis ℂ L).coord l
      ((s n).val (i a) z - g a z)) 2 (volume.restrict (D a))) atTop (𝓝 0))
    (hb : ∀ a l, Tendsto (fun n => lpNorm (fun z => (Module.finBasis ℂ L).coord l
      ⁅higgsPart P (i a) z,(s n).val (i a) z⁆)
      2 (volume.restrict (D a))) atTop (𝓝 0)) :
    ∃ t ∈ flatSections P, Tendsto (fun n => sectionMass i W (s n - t)) atTop (𝓝 0) := by
  have hcov' (x : X) : ∃ a, x ∈ (j.e (i a)).source ∧ j.e (i a) x ∈ interior (D a) := by
    obtain ⟨a,ha,hz⟩ := hcov x
    exact ⟨a,ha,hW a (interior_subset hz)⟩
  have hg' (a) (l : L →ₗ[ℂ] ℂ) : ContinuousOn (fun z => l (g a z)) (D a) :=
    fun z hz => (hg a z hz l).continuousAt.continuousWithinAt
  obtain ⟨t,ht,he⟩ := glue_limits P i D hcov' g (fun a z hz => hg a z (interior_subset hz))
    (fun a => bracket_zero_of_lp P s (i a) _ (hd a) (hi a) _ (hg' a) (hc a) (hb a))
    (fun a b => lp_transition J s (i a) (i b) _ _ (hd a) (hd b) (hi a) (hi b) _ _
      (hg' a) (hg' b) (hc a) (hc b))
  exact ⟨t,ht,mass_converges s t i W D hd hw (fun a => (hW a).trans interior_subset)
    hi g hg' (fun a z hz => he _ _ (hi a (interior_subset (hW a hz))) (hW a hz)) hc⟩

end ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
end
