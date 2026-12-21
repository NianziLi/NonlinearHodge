import NonlinearBKNMorphism.Analysis.HarmonicMaps.EquivariantHeatSliceCompactness
import Mathlib

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic

variable {S X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [MeasurableSpace S] {σ : Measure X} {ν : Measure S} {p : X → S}

/-- A lifted measure agrees with the downstairs measure on each sheet.
Only domination on sufficiently small neighborhoods is needed. -/
def LocalSheetBound (p : X → S) (σ : Measure X) (ν : Measure S) : Prop :=
  ∀ x, ∃ D ∈ 𝓝 x, Measure.map p (σ.restrict D) ≤ ν

theorem finiteSheetBound (hp : Measurable p) (hs : LocalSheetBound p σ ν)
    {K : Set X} (hk : IsCompact K) :
    ∃ N : ℕ, Measure.map p (σ.restrict K) ≤ N • ν := by
  refine hk.induction_on (p := fun A => ∃ N : ℕ, Measure.map p (σ.restrict A) ≤ N • ν) ?_ ?_ ?_ ?_
  · exact ⟨0,by simp⟩
  · rintro A B h ⟨N,hN⟩
    exact ⟨N,le_trans (Measure.map_mono (Measure.restrict_mono h le_rfl) hp) hN⟩
  · rintro A B ⟨m,hm⟩ ⟨n,hn⟩
    refine ⟨m+n,(Measure.map_mono (Measure.restrict_union_le A B) hp).trans ?_⟩
    rw [Measure.map_add _ _ hp,add_smul]
    exact add_le_add hm hn
  · intro x _
    obtain ⟨D,hD,hd⟩ := hs x
    exact ⟨D,mem_nhdsWithin_of_mem_nhds hD,1,by simpa using hd⟩

def heatWindow (j : ℕ) := Ioo ((j : ℝ) + 1) (j + 3)
def shiftedDensity (p : X → S) (f : S × ℝ → ℝ) (j : ℕ) (z : X × ℝ) : ℝ :=
  f (p z.1, z.2 + (j + 2 : ℝ))

private theorem shiftedVolume (j : ℕ) :
    Measure.map (fun t : ℝ => t + (j + 2 : ℝ)) (volume.restrict (Ioo (-1:ℝ) 1)) =
    volume.restrict (heatWindow j) := by
  have h := (measurePreserving_add_right (volume : Measure ℝ) ((j:ℝ)+2)).restrict_preimage
    (s := heatWindow j) measurableSet_Ioo
  have he : (fun t : ℝ => t + (j + 2 : ℝ)) ⁻¹' heatWindow j = Ioo (-1:ℝ) 1 := by
    ext t
    simp only [mem_preimage,heatWindow,mem_Ioo]
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  rw [← he]
  exact h.map_eq

omit [TopologicalSpace X] in
lemma shiftedControl [SFinite σ] (hp : Measurable p)
    {U : Set X} {N : ℕ} (hb : Measure.map p (σ.restrict U) ≤ N • ν)
    (j : ℕ) (f : S × ℝ → ℝ) (hf : ∀ z, 0 ≤ f z)
    (hi : Integrable f (ν.prod (volume.restrict (heatWindow j)))) :
    IntegrableOn (shiftedDensity p f j) (U ×ˢ Ioo (-1:ℝ) 1) (σ.prod volume) ∧
    localIntegral σ U (shiftedDensity p f j) ≤
      N * ∫ z, f z ∂(ν.prod (volume.restrict (heatWindow j))) := by
  let μ := σ.prod (volume : Measure ℝ)
  let D := U ×ˢ Ioo (-1:ℝ) 1
  let P := Prod.map p (fun t : ℝ => t + (j + 2 : ℝ))
  let m := ν.prod (volume.restrict (heatWindow j))
  have ht : Measurable (fun t : ℝ => t + (j + 2 : ℝ)) := measurable_id.add_const _
  have hm : Measurable P := hp.prodMap ht
  have hc : Measure.map P (μ.restrict D) ≤ N • m := by
    unfold P μ D m
    rw [← Measure.prod_restrict,← Measure.map_prod_map _ _ hp ht,shiftedVolume,
      ← Measure.prod_smul_left]
    exact Measure.prod_mono hb le_rfl
  have hN : Integrable f (N • m) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞]
    exact hi.smul_measure (by simp)
  have h := hN.mono_measure hc
  refine ⟨(integrable_map_measure h.aestronglyMeasurable hm.aemeasurable).mp h,?_⟩
  have hh := integral_mono_measure hc (ae_of_all _ hf) hN
  rw [integral_map hm.aemeasurable h.aestronglyMeasurable,← Nat.cast_smul_eq_nsmul ℝ≥0∞,
    integral_smul_measure,ENNReal.toReal_natCast,smul_eq_mul] at hh
  exact hh


def baseEnergy (ν : Measure S) (e : S × ℝ → ℝ) (t : ℝ) := ∫ x, e (x,t) ∂ν

/-- The energy is the integral of |du|², without the factor 1/2. -/
structure Dissipation (ν : Measure S) (e q : S × ℝ → ℝ) : Prop where
  positiveE : ∀ z, 0 ≤ e z
  positiveQ : ∀ z, 0 ≤ q z
  slab : ∀ a b : ℝ, 0 < a → a < b →
    Integrable e (ν.prod (volume.restrict (Ioo a b))) ∧
    Integrable q (ν.prod (volume.restrict (Ioo a b)))
  balance : ∀ a b : ℝ, 0 < a → a < b →
    baseEnergy ν e a - baseEnergy ν e b =
      2 * ∫ z, q z ∂(ν.prod (volume.restrict (Ioo a b)))

namespace Dissipation

variable {e q : S × ℝ → ℝ}

lemma decreasing (h : Dissipation ν e q) : AntitoneOn (baseEnergy ν e) (Ioi 0) := by
  intro a ha b _ hab
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  apply sub_nonneg.mp
  rw [h.balance a b ha hlt]
  exact mul_nonneg (by norm_num) (integral_nonneg h.positiveQ)

lemma tail (h : Dissipation ν e q) :
    Tendsto (fun j => ∫ z, q z ∂(ν.prod (volume.restrict (heatWindow j)))) atTop (𝓝 0) := by
  let E : ℕ → ℝ := fun j => baseEnergy ν e (j+1)
  have hm : Antitone E := by
    intro i j hij
    exact h.decreasing (by rw [mem_Ioi]; positivity) (by rw [mem_Ioi]; positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hb : BddBelow (range E) := by
    use 0
    rintro _ ⟨j,rfl⟩
    exact integral_nonneg fun _ => h.positiveE _
  have hlim := tendsto_atTop_ciInf hm hb
  have hd := (hlim.sub (hlim.comp (tendsto_add_atTop_nat 2))).div_const (2:ℝ)
  rw [sub_self,zero_div] at hd
  apply hd.congr'
  refine Eventually.of_forall fun j => ?_
  have he : E (j+2) = baseEnergy ν e (j+3) := by
    unfold E
    congr 1
    push_cast
    ring
  change (E j - E (j+2)) / 2 = _
  rw [he]
  unfold E heatWindow
  rw [h.balance _ _ (by positivity) (by linarith)]
  ring

lemma window [SFinite ν] (h : Dissipation ν e q) (j : ℕ) :
    (∫ z, e z ∂(ν.prod (volume.restrict (heatWindow j)))) ≤ 2 * baseEnergy ν e 1 := by
  have hi := (h.slab (j+1) (j+3) (by positivity) (by linarith)).1
  unfold heatWindow
  rw [integral_prod_symm e hi]
  have hcomp : IntegrableOn (fun t => ∫ x, e (x,t) ∂ν) (Ioo ((j:ℝ)+1) (j+3)) volume :=
    hi.integral_prod_right
  have hc : IntegrableOn (fun _ : ℝ => baseEnergy ν e 1) (Ioo ((j:ℝ)+1) (j+3)) volume :=
    continuous_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  refine le_trans (setIntegral_mono_on hcomp hc measurableSet_Ioo ?_) ?_
  · intro t ht
    exact h.decreasing (by simp) (by exact lt_trans (by positivity) ht.1)
      (le_trans (by simp) ht.1.le)
  · rw [setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Ioo,
        show (j:ℝ)+3-(j+1) = 2 by ring,ENNReal.toReal_ofReal (by norm_num)]

/-- Positive-time translates, pulled up to the cover, meet the three
space-time integral conditions in heat slice compactness. -/
theorem shiftedEstimates [SFinite σ] [SFinite ν] (h : Dissipation ν e q)
    (hp : Measurable p) (hs : LocalSheetBound p σ ν)
    {U : Set X} (hU : IsCompact (closure U)) :
    (∀ j, IntegrableOn (shiftedDensity p e j) (U ×ˢ Ioo (-1:ℝ) 1) (σ.prod volume) ∧
      IntegrableOn (shiftedDensity p q j) (U ×ˢ Ioo (-1:ℝ) 1) (σ.prod volume)) ∧
    (∃ C : ℝ, ∀ j, localIntegral σ U (shiftedDensity p e j) ≤ C) ∧
      Tendsto (fun j => localIntegral σ U (shiftedDensity p q j)) atTop (𝓝 0) := by
  obtain ⟨N,hN⟩ := finiteSheetBound hp hs hU
  have hb : Measure.map p (σ.restrict U) ≤ N • ν :=
    (Measure.map_mono (Measure.restrict_mono subset_closure le_rfl) hp).trans hN
  have he (j : ℕ) := shiftedControl hp hb j e h.positiveE
    (h.slab (j+1) (j+3) (by positivity) (by linarith)).1
  have hq (j : ℕ) := shiftedControl hp hb j q h.positiveQ
    (h.slab (j+1) (j+3) (by positivity) (by linarith)).2
  refine ⟨fun j => ⟨(he j).1,(hq j).1⟩,⟨N * (2 * baseEnergy ν e 1),fun j =>
    (he j).2.trans (mul_le_mul_of_nonneg_left (h.window j) (by positivity))⟩,?_⟩
  exact squeeze_zero (fun _ => integral_nonneg fun _ => h.positiveQ _) (fun j => (hq j).2)
    (by simpa only [mul_zero] using h.tail.const_mul (N:ℝ))

end Dissipation
end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
end
