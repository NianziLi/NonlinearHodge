import ComplexFiberBundle.Geometry.HodgeVariation.TangentWindowLimits
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
namespace ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
open PlanarDolbeault
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}

namespace TangentLimit

private theorem windows [CompactSpace X] (j : CurveAtlas X ι) :
    ∃ (k : ℕ) (i : Fin k → ι) (W : Fin k → Set ℂ),
      (∀ a, IsCompact (W a)) ∧ (∀ a, W a ⊆ (j.e (i a)).target) ∧
      ∀ x : X, ∃ a, x ∈ (j.e (i a)).source ∧ j.e (i a) x ∈ interior (W a) := by
  classical
  choose i hi using j.cover
  have h (x : X) := Metric.nhds_basis_closedBall.mem_iff.mp
    ((j.e (i x)).open_target.mem_nhds ((j.e (i x)).map_source (hi x)))
  choose r hr hsub using h
  let W := fun x => Metric.closedBall (j.e (i x) x) (r x)
  let U := fun x => (j.e (i x)).source ∩ (j.e (i x)) ⁻¹' interior (W x)
  have ho (x : X) : IsOpen (U x) :=
    (j.e (i x)).continuousOn.isOpen_inter_preimage (j.e (i x)).open_source isOpen_interior
  have hu : univ ⊆ ⋃ x, U x := fun x _ => mem_iUnion.mpr
    ⟨x,hi x,mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ (hr x))⟩
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover U ho hu
  let e := (Fintype.equivFin t).symm
  let p := fun a => (e a).val
  refine ⟨_,fun a => i (p a),fun a => W (p a),fun _ => isCompact_closedBall _ _,
    fun a => hsub (p a),?_⟩
  intro x
  obtain ⟨y,hy⟩ := mem_iUnion.mp (ht (mem_univ x))
  obtain ⟨hyt,hyu⟩ := mem_iUnion.mp hy
  obtain ⟨a,ha⟩ := e.surjective ⟨y,hyt⟩
  have he : p a = y := congrArg Subtype.val ha
  exact ⟨a,show x ∈ U (p a) by rwa [he]⟩

private def scaled (c : ℂ) (v : TangentField j) : TangentField j where
  v i := c • v.v i
  smooth i z hz := contDiffAt_const.mul (v.smooth i z hz)
  law i k x hi hk := by
    simp only [Pi.smul_apply,smul_eq_mul]
    linear_combination c * v.law i k x hi hk

private def scaledRep (c : ℂ) (m : BeltramiRep j) : BeltramiRep j where
  v i := c • m.v i
  smooth i z hz := contDiffAt_const.mul (m.smooth i z hz)
  law i k x hi hk := by
    simp only [Pi.smul_apply,smul_eq_mul]
    linear_combination c * m.law i k x hi hk

private def zeroRep (j : CurveAtlas X ι) : BeltramiRep j where
  v _ := 0
  smooth _ _ _ := contDiffAt_const
  law _ _ _ _ _ := by simp

private theorem rescale {v : ℕ → TangentField j} {m : ℕ → BeltramiRep j} {μ : BeltramiRep j}
    (h : Approx v m μ) (φ : ℕ → ℕ) (c : ℕ → ℂ) (hc : Tendsto (fun n => ‖c n‖) atTop (𝓝 0)) :
    Approx (fun n => scaled (c n) (v (φ n)))
      (fun n => scaledRep (c n) (m (φ n))) (zeroRep j) := by
  refine ⟨fun n i z hz => (h.1 (φ n) i z hz).scale (c n),?_⟩
  intro i K hK hi
  have h' := h.2 i K hK hi
  unfold Converges at h' ⊢
  obtain ⟨C,hC⟩ := h'.bddAbove_range
  have hb (n : ℕ) : lpNorm ((m n).v i) 2 (volume.restrict K) ≤
      C + lpNorm (μ.v i) 2 (volume.restrict K) := by
    have he := hC (mem_range_self n)
    have hμ : ContinuousOn (μ.v i) K := fun z hz =>
      (μ.smooth _ _ (hi hz)).continuousAt.continuousWithinAt
    rw [← sub_add_cancel ((m n).v i) (μ.v i)]
    exact (lpNorm_add_le (lp_compact hK (show ContinuousOn ((m n).v i - μ.v i) K from
      ContinuousOn.sub (fun z hz =>
        ((m n).smooth _ _ (hi hz)).continuousAt.continuousWithinAt) hμ))
        (by norm_num)).trans (add_le_add he le_rfl)
  have lim := hc.mul_const (C + lpNorm (μ.v i) 2 (volume.restrict K))
  rw [zero_mul] at lim
  refine squeeze_zero (fun _ => lpNorm_nonneg) ?_ lim
  intro n
  change lpNorm (c n • (m (φ n)).v i - 0) 2 (volume.restrict K) ≤ _
  rw [sub_zero,lpNorm_const_smul]
  exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)

variable {k : ℕ} (i : Fin k → ι) (W : Fin k → Set ℂ)

private def mass (v : TangentField j) : ℝ :=
  ∑ a, lpNorm (v.v (i a)) 2 (volume.restrict (W a))

private theorem mass_le (v : TangentField j) (a : Fin k) :
    lpNorm (v.v (i a)) 2 (volume.restrict (W a)) ≤ mass i W v :=
  Finset.single_le_sum (f := fun b => lpNorm (v.v (i b)) 2 (volume.restrict (W b)))
    (fun _ _ => lpNorm_nonneg) (Finset.mem_univ a)

private theorem mass_scaled (v : TangentField j) (c : ℂ) :
    mass i W (scaled c v) = ‖c‖ * mass i W v := by
  unfold mass
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => lpNorm_const_smul c (v.v (i a)) _

theorem bounded_of_approx
    (hW : ∀ a, IsCompact (W a)) (hw : ∀ a, W a ⊆ (j.e (i a)).target)
    (hc : ∀ x : X, ∃ a, x ∈ (j.e (i a)).source ∧ j.e (i a) x ∈ interior (W a))
    (hj : ∀ V : TangentField j, (∀ i z, z ∈ (j.e i).target → ScalarBar (V.v i) z 0) →
      ∀ i z, z ∈ (j.e i).target → V.v i z = 0)
    {v : ℕ → TangentField j} {m : ℕ → BeltramiRep j} {μ : BeltramiRep j}
    (h : Approx v m μ) : Bounded v := by
  suffices hb : ∃ C : ℝ, ∀ n, mass i W (v n) ≤ C by
    obtain ⟨C,hC⟩ := hb
    exact from_windows i W hW hw hc v C fun n a => (mass_le _ _ _ a).trans (hC n)
  by_contra h'
  push Not at h'
  choose φ hφ using fun n : ℕ => h' (n+1)
  let M (n : ℕ) := mass i W (v (φ n))
  have hM (n) : 0 < M n := lt_trans (by positivity) (hφ n)
  let c (n : ℕ) := ((M n : ℂ)⁻¹)
  have he (n) : ‖c n‖ = (M n)⁻¹ := by
    rw [show c n = (M n : ℂ)⁻¹ from rfl, norm_inv,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (hM n)]
  have ht : Tendsto (fun n => ‖c n‖) atTop (𝓝 0) := by
    simp only [he]
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
      (fun n : ℕ => show (n : ℝ) ≤ M n from (le_add_of_nonneg_right zero_le_one).trans (hφ n).le)
      tendsto_natCast_atTop_atTop)
  let u := fun n => scaled (c n) (v (φ n))
  have hu (n) : mass i W (u n) = 1 := by
    rw [show u n = scaled (c n) (v (φ n)) from rfl,mass_scaled,he]
    exact inv_mul_cancel₀ (hM n).ne'
  have hbu := from_windows i W hW hw hc u 1 fun n a => (mass_le _ _ _ a).trans_eq (hu n)
  obtain ⟨σ,V,_,hd,hl⟩ := bounded_limit (rescale h φ c ht) hbu i W hW hw hc
  have hv := hj V hd
  have hv' (a : Fin k) :
      Tendsto (fun n => lpNorm ((u (σ n)).v (i a)) 2 (volume.restrict (W a))) atTop (𝓝 0) := by
    have hlim := hl (i a) (W a) (hW a) (hw a)
    unfold Converges at hlim
    refine hlim.congr ?_
    intro n
    rw [← toReal_eLpNorm,← toReal_eLpNorm]
    apply congrArg ENNReal.toReal
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem (hW a).measurableSet] with z hz
    rw [Pi.sub_apply,hv _ _ (hw a hz),sub_zero]
    rfl
  have hlim : Tendsto (fun n => mass i W (u (σ n))) atTop (𝓝 0) := by
    simpa only [mass, Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun a _ => hv' a)
  obtain ⟨n,hn⟩ := (hlim.eventually (gt_mem_nhds zero_lt_one)).exists
  exact (hu (σ n)).not_lt hn

end TangentLimit
open TangentLimit

/-- Compactness of approximate solutions of the tangent Dolbeault equation
on a compact curve without nonzero holomorphic tangent fields. -/
theorem tangent_compact [CompactSpace X]
    (hj : ∀ V : TangentField j, (∀ i z, z ∈ (j.e i).target → ScalarBar (V.v i) z 0) →
      ∀ i z, z ∈ (j.e i).target → V.v i z = 0)
    (v : ℕ → TangentField j) (m : ℕ → BeltramiRep j) (μ : BeltramiRep j)
    (hd : ∀ n i z, z ∈ (j.e i).target → ScalarBar ((v n).v i) z ((m n).v i z))
    (hc : ∀ i K, IsCompact K → K ⊆ (j.e i).target →
      Tendsto (fun n => lpNorm ((m n).v i - μ.v i) 2 (volume.restrict K)) atTop (𝓝 0)) :
    ∃ (σ : ℕ → ℕ) (V : TangentField j), StrictMono σ ∧
      (∀ i z, z ∈ (j.e i).target → ScalarBar (V.v i) z (μ.v i z)) ∧
      ∀ i K, IsCompact K → K ⊆ (j.e i).target →
        Tendsto (fun n => lpNorm ((v (σ n)).v i - V.v i) 2 (volume.restrict K)) atTop (𝓝 0) := by
  obtain ⟨k,i,W,hW,hw,hcov⟩ := windows j
  have h : Approx v m μ := ⟨hd,hc⟩
  exact bounded_limit h (bounded_of_approx i W hW hw hcov hj h) i W hW hw hcov


end ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
end
