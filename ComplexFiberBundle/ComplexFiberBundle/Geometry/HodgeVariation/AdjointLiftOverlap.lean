import ComplexFiberBundle.Geometry.HodgeVariation.AdjointCorrection
noncomputable section
open Set Filter
open scoped Topology ContDiff
open NonlinearHodge.PaperGeometry.MultiComplexRegularity

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ComplexSemisimple
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {G Z η : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    {H : Charts G Z η} {e : η}

open NzLean.Algebra.SemisimpleAdjointCovering

variable (h : ComplexSemisimple H e)

namespace GaugeLimit

variable {a b : ℕ → ℂ → G} {A B : ℂ → Op Z} {U V : Set ℂ}
    (D : GaugeLimit H e a A U) (E : GaugeLimit H e b B V)
    (K : LiftChart H e) {z w : ℂ} {t : G}

def Overlap (a b : ℕ → ℂ → G) (z w : ℂ) (t : G) : Prop :=
  ∃ (φ : ℕ × ℂ → ℂ) (T S : ℕ × ℂ → G),
    Tendsto φ (atTop ×ˢ 𝓝 z) (𝓝 w) ∧
    Tendsto T (atTop ×ˢ 𝓝 z) (𝓝 t) ∧
    Tendsto S (atTop ×ˢ 𝓝 z) (𝓝 t⁻¹) ∧
    ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 z, a p.1 p.2 = T p * b p.1 (φ p) * S p

include h D E
theorem overlap_limit (hz : z ∈ U) (hw : w ∈ V) (ho : Overlap a b z w t) :
    A z = adjointAt H e t * B w * adjointAt H e t⁻¹ := by
  obtain ⟨φ,T,S,hφ,hT,hS,he⟩ := ho
  apply tendsto_nhds_unique (D.limit z hz)
  have hs := (((h.adjoint_continuous.tendsto t).comp hT).mul
    ((E.limit w hw).comp (tendsto_fst.prodMk hφ))).mul
      ((h.adjoint_continuous.tendsto t⁻¹).comp hS)
  apply hs.congr'
  filter_upwards [he] with p hp
  simp only [hp,h.ad_mul,Function.comp_apply]

omit D in
theorem ratio_limit {ι : Type*} {l : Filter ι} {m : ι → ℕ} {u v : ι → ℂ} {r : ι → G}
    (hw : w ∈ V) (ho : Overlap a b z w t) (hm : Tendsto m l atTop)
    (hu : Tendsto u l (𝓝 z)) (hv : Tendsto v l (𝓝 w)) (hr : Tendsto r l (𝓝 t)) :
    Tendsto (fun i => a (m i) (u i) * (r i * b (m i) (v i) * (r i)⁻¹)⁻¹) l (𝓝 1) := by
  obtain ⟨φ,T,S,hφ,hT,hS,he⟩ := ho
  have hh := hm.prodMk hu
  have h₁ := E.limit w hw
  have h₂ := h.inverse_adjoint_tendsto h₁ (op_unit (E.bij _ hw))
  have h₃ := (op_inverse_id (op_unit (E.bij _ hw))).1
  have h₄ := h.moving_ratio_tendsto h₁ h₂ h₃ (E.cont w hw) hm (hφ.comp hh) hv
  have h₅ : Tendsto (fun i => S (m i,u i) * r i) l (𝓝 1) := by
    simpa only [Function.comp_def,inv_mul_cancel] using (hS.comp hh).mul hr
  have h₆ := h.conjugate_tendsto (h₁.comp (hm.prodMk hv)) (h₂.comp (hm.prodMk hv)) h₃ h₅
  have hl := (((hT.comp hh).mul h₄).mul h₆).mul hr.inv
  rw [mul_one,mul_one,mul_inv_cancel] at hl
  apply hl.congr'
  filter_upwards [hh.eventually he] with i hi
  simp only [Function.comp_apply] at *
  rw [hi]
  group

theorem overlap_corrected {ι : Type*} {l : Filter ι} {m : ι → ℕ} {u v : ι → ℂ} {r : ι → G}
    (hz : z ∈ U) (hw : w ∈ V) (ho : Overlap a b z w t) (hm : Tendsto m l atTop)
    (hu : Tendsto u l (𝓝 z)) (hv : Tendsto v l (𝓝 w)) (hr : Tendsto r l (𝓝 t))
    (he : ∀ᶠ i in l, Overlap a b (u i) (v i) (r i)) :
    ∀ᶠ i in l, K.corrected (a (m i) (u i)) (A (u i)) =
      r i * K.corrected (b (m i) (v i)) (B (v i)) * (r i)⁻¹ := by
  have h₁ := (D.correction_limit h K hz).comp (hm.prodMk hu)
  have h₂ := (E.correction_limit h K hw).comp (hm.prodMk hv)
  have h₃ := E.ratio_limit h hw ho hm hu hv hr
  have hl := (h₁.inv.mul h₃).mul ((hr.mul h₂).mul hr.inv)
  simp only [inv_one,mul_one,mul_inv_cancel] at hl
  have ht : Tendsto (fun i => K.corrected (a (m i) (u i)) (A (u i)) *
      (r i * K.corrected (b (m i) (v i)) (B (v i)) * (r i)⁻¹)⁻¹) l (𝓝 1) := by
    apply hl.congr'
    filter_upwards with i
    simp only [LiftChart.corrected,Function.comp_apply]
    group
  filter_upwards [ht.eventually h.local_kernel,he,(hm.prodMk hu).eventually (D.correct_near h K hz),
    (hm.prodMk hv).eventually (E.correct_near h K hw),hu (D.openSet.mem_nhds hz),
    hv (E.openSet.mem_nhds hw)] with i hi hi' ha hb ha' hb'
  apply mul_inv_eq_one.mp
  apply hi
  have heq := D.overlap_limit h E ha' hb' hi'
  rw [← hb.1] at heq
  rw [h.ad_mul,ha.1,heq,← h.ad_mul,← h.ad_mul,h.ad_mul_inv]

end GaugeLimit

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ComplexSemisimple
end
