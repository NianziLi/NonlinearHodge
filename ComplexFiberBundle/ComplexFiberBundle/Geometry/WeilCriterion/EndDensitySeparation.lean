import ComplexFiberBundle.Geometry.WeilCriterion.EndDensityOverlap
import ComplexFiberBundle.Geometry.WeilCriterion.CompactKernelSeparation
import Mathlib.Topology.ContinuousMap.Compact

/-! # Arbitrary-rank Serre separation for smooth End(A) (1,1)-densities -/

noncomputable section

open TopologicalSpace Topology Set Filter MeasureTheory
open scoped Manifold ContDiff Classical
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.Weil
open NonlinearHodge.PaperGeometry.Weil.Remak
open NonlinearHodge.PaperGeometry.LocalDolbeault
open NonlinearHodge.PaperGeometry.CauchyTransform

namespace ComplexFiberBundle.Cohomology.SerreDuality

private def EndW (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] : Type := V →L[ℂ] V

private instance {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] :
    NormedAddCommGroup (EndW V) :=
  inferInstanceAs (NormedAddCommGroup (V →L[ℂ] V))

private instance {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] :
    NormedSpace ℂ (EndW V) :=
  inferInstanceAs (NormedSpace ℂ (V →L[ℂ] V))

private instance {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] :
    CompleteSpace (EndW V) :=
  inferInstanceAs (CompleteSpace (V →L[ℂ] V))

private instance {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] :
    FiniteDimensional ℂ (EndW V) :=
  inferInstanceAs (FiniteDimensional ℂ (V →L[ℂ] V))

private def endWEquiv (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] :
    (V →L[ℂ] V) ≃L[ℂ] EndW V :=
  ContinuousLinearEquiv.refl ℂ (V →L[ℂ] V)

private def traceInvW {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] :
    (EndW V →L[ℂ] ℂ) →L[ℂ] (V →L[ℂ] V) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun φ => traceEquiv.symm (φ.comp (endWEquiv V).toContinuousLinearMap)
      map_add' := fun φ₁ φ₂ => by rw [← map_add]; rfl
      map_smul' := fun c φ => by rw [← map_smul]; rfl }

section KernelBridge

private abbrev XSpace (ι V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] (K : ι → Set ℂ) :=
  ∀ j : ι, C(↥(K j), EndW V)

variable {S ι V : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [T2Space S] [Fintype ι]
    {O : ι → Opens S} {J : ι → ι → S → ℂ →L[ℂ] ℂ}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

local notation "EndV" => V →L[ℂ] V

private def resMap (e : CurveFrames O J) (A : Remak.Bundle O V)
    (K : ι → Set ℂ) (hK_sub : ∀ i, K i ⊆ (e.chart i).target) :
    densitySubmodule e A →ₗ[ℂ] XSpace ι V K where
  toFun y j :=
    { toFun := fun z => y.1 j z.val
      continuous_toFun :=
        ((y.2.1 j).continuousOn.comp_continuous continuous_subtype_val (fun z => hK_sub j z.2)) }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def extM (M : Set ℂ) (η : ℂ → ℝ) (g : C(↥M, ℂ)) (u : ℂ) : ℂ :=
  if hu : u ∈ M then (η u : ℂ) * g ⟨u, hu⟩ else 0

private lemma extM_continuous {M : Set ℂ} (hM : IsCompact M) {η : ℂ → ℝ} (hη : Continuous η)
    (hη0 : ∀ z ∉ M, η z = 0) (g : C(↥M, ℂ)) : Continuous (extM M η g) := by
  change Continuous (fun u => if hu : u ∈ M then (η u : ℂ) • g ⟨u, hu⟩ else 0)
  exact continuous_mul_cutoff_subtype hM (fun u => (η u : ℂ)) (Complex.continuous_ofReal.comp hη)
    (fun u hu => by simp [hη0 u hu]) g

private lemma extM_eq_zero_of_notMem {M : Set ℂ} {η : ℂ → ℝ} (g : C(↥M, ℂ)) {u : ℂ} (hu : u ∉ M) :
    extM M η g u = 0 :=
  dif_neg hu

private lemma extM_norm_le {M : Set ℂ} (hM : IsCompact M) [CompactSpace ↥M] {η : ℂ → ℝ} (hη : Continuous η)
    (hη0 : ∀ z ∉ M, η z = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : C(↥M, ℂ)) (u : ℂ), ‖extM M η g u‖ ≤ C * ‖g‖ := by
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℂ, |η u| ≤ C := by
    by_cases hne : M.Nonempty
    · obtain ⟨m, hm, hmax⟩ := hM.exists_isMaxOn hne (hη.abs.continuousOn)
      refine ⟨max (|η m|) 0, le_max_right _ _, fun u => ?_⟩
      by_cases hu : u ∈ M
      · exact (hmax hu).trans (le_max_left _ _)
      · rw [hη0 u hu, abs_zero]; exact le_max_right _ _
    · refine ⟨0, le_rfl, fun u => ?_⟩
      rw [hη0 u (by simp [Set.not_nonempty_iff_eq_empty.mp hne]), abs_zero]
  refine ⟨C, hC0, fun g u => ?_⟩
  unfold extM
  split_ifs with hu
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hC u) (g.norm_coe_le_norm ⟨u, hu⟩) (norm_nonneg _) hC0
  · rw [norm_zero]
    exact mul_nonneg hC0 (norm_nonneg _)

private def pushContFun (e : CurveFrames O J) (A : Remak.Bundle O V)
    (K : ι → Set ℂ) (hK_sub : ∀ i, K i ⊆ (e.chart i).target)
    (i : ι) {M : Set ℂ} (hM : IsCompact M) (hMs : M ⊆ (e.chart i).target)
    {η : ℂ → ℝ} (hη : Continuous η) (hη0 : ∀ z ∉ M, η z = 0)
    (g : C(↥M, ℂ)) (B : EndW V) : XSpace ι V K := fun j =>
  { toFun := fun z => endWEquiv V (push e A i (fun u => extM M η g u • (endWEquiv V).symm B) j z.val)
    continuous_toFun := by
      have hα : Continuous (fun c : ℂ => c * star c) := continuous_id.mul Complex.continuous_conj
      have hcont : ContinuousOn (myPushBy e A (fun c => c * star c) i
          (fun u => extM M η g u • (endWEquiv V).symm B) j) (e.chart j).target :=
        myPushBy_continuousOn e A _ hα i _
          ((extM_continuous hM hη hη0 g).smul continuous_const)
          hM hMs (fun u hu => by
            change extM M η g u • (endWEquiv V).symm B = 0
            rw [extM_eq_zero_of_notMem g hu, zero_smul]) j
      exact (endWEquiv V).continuous.comp
        (hcont.comp_continuous continuous_subtype_val (fun z => hK_sub j z.2)) }

private lemma pushCont_sc_bound (e : CurveFrames O J) (A : Remak.Bundle O V)
    (K : ι → Set ℂ) (hk : ∀ i, IsCompact (K i)) (hK_sub : ∀ i, K i ⊆ (e.chart i).target)
    (i : ι) {M : Set ℂ} (hM : IsCompact M)
    (hMs : M ⊆ (e.chart i).target) (j : ι) :
    let S_M := (e.chart i).symm '' M
    let S_ij : Set S := ((e.chart j).symm '' K j) ∩ S_M
    let Z_ij : Set ℂ := (e.chart j) '' S_ij
    ∃ Cj : ℝ, 0 ≤ Cj ∧ Z_ij ⊆ (coord' e i j).source ∧
      ∀ w ∈ Z_ij,
        ‖deriv (coord' e i j) w * star (deriv (coord' e i j) w)‖ *
          (‖A.T i j ((e.chart j).symm w)‖ * ‖A.T j i ((e.chart j).symm w)‖) ≤ Cj := by
  intro S_M S_ij Z_ij
  have hSM : IsCompact S_M := hM.image_of_continuousOn ((e.chart i).symm.continuousOn.mono hMs)
  have hSij : IsCompact S_ij :=
    ((hk j).image_of_continuousOn ((e.chart j).symm.continuousOn.mono (hK_sub j))).inter hSM
  have hSij_sub : S_ij ⊆ (O j : Set S) ∩ O i := by
    rintro s ⟨⟨z, hz, rfl⟩, ⟨u, hu, he⟩⟩
    refine ⟨?_, ?_⟩
    · change (e.chart j).symm z ∈ (O j : Set S); rw [← e.source]
      exact (e.chart j).map_target (hK_sub j hz)
    · rw [← he]; change (e.chart i).symm u ∈ (O i : Set S); rw [← e.source]
      exact (e.chart i).map_target (hMs hu)
  have hZij : IsCompact Z_ij :=
    hSij.image_of_continuousOn ((e.chart j).continuousOn.mono fun s hs => e.mem (hSij_sub hs).1)
  have hZij_src : Z_ij ⊆ (coord' e i j).source := by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨(e.chart j).map_source (e.mem (hSij_sub hs).1), ?_⟩
    change (e.chart j).symm (e.chart j s) ∈ (e.chart i).source
    rw [(e.chart j).left_inv (e.mem (hSij_sub hs).1)]
    exact e.mem (hSij_sub hs).2
  let sc : ℂ → ℝ := fun w => ‖deriv (coord' e i j) w * star (deriv (coord' e i j) w)‖ *
    (‖A.T i j ((e.chart j).symm w)‖ * ‖A.T j i ((e.chart j).symm w)‖)
  have hsc_cont : ContinuousOn sc Z_ij := fun w hw => by
    have hw_src := hZij_src hw
    have hi : (e.chart j).symm w ∈ O i := by
      change _ ∈ (O i : Set S); rw [← e.source]; exact hw_src.2
    have hj : (e.chart j).symm w ∈ O j := by
      change _ ∈ (O j : Set S); rw [← e.source]; exact (e.chart j).map_target hw_src.1
    have hws : e.chart j ((e.chart j).symm w) = w := (e.chart j).right_inv hw_src.1
    have hc : ContinuousAt (deriv (coord' e i j)) w :=
      ((coord'_diff e i j).analyticOnNhd (coord' e i j).open_source w hw_src).deriv.continuousAt
    have hT (l m : ι) (hl : (e.chart j).symm w ∈ O l) (hm : (e.chart j).symm w ∈ O m) :
        ContinuousAt (fun t => A.T l m ((e.chart j).symm t)) w := by
      have hd := e.in_chart hj ((A.hol l m).mdifferentiableAt
        (((O l).isOpen.inter (O m).isOpen).mem_nhds (show (e.chart j).symm w ∈ (O l ∩ O m : Set S) from ⟨hl, hm⟩)))
      rw [hws] at hd
      exact hd.continuousAt
    have h1 : ContinuousAt (fun t => ‖deriv (coord' e i j) t * star (deriv (coord' e i j) t)‖) w :=
      (hc.mul (continuous_star.continuousAt.comp hc)).norm
    have h2 : ContinuousAt (fun t => ‖A.T i j ((e.chart j).symm t)‖ * ‖A.T j i ((e.chart j).symm t)‖) w :=
      (hT i j hi hj).norm.mul (hT j i hj hi).norm
    exact (h1.mul h2).continuousWithinAt
  by_cases hne : Z_ij.Nonempty
  · obtain ⟨w₀, hw₀, hmax⟩ := hZij.exists_isMaxOn hne hsc_cont
    exact ⟨max (sc w₀) 0, le_max_right _ _, hZij_src, fun w hw => (hmax hw).trans (le_max_left _ _)⟩
  · exact ⟨0, le_rfl, hZij_src, fun w hw => False.elim (hne ⟨w, hw⟩)⟩

private lemma pushCont_bound_j (e : CurveFrames O J) (A : Remak.Bundle O V)
    (K : ι → Set ℂ) (hk : ∀ i, IsCompact (K i)) (hK_sub : ∀ i, K i ⊆ (e.chart i).target)
    (i : ι) {M : Set ℂ} (hM : IsCompact M) [CompactSpace ↥M]
    (hMs : M ⊆ (e.chart i).target) {η : ℂ → ℝ} (hη : Continuous η) (hη0 : ∀ z ∉ M, η z = 0)
    {Cη : ℝ} (hCη0 : 0 ≤ Cη) (hCη : ∀ (g : C(↥M, ℂ)) (u : ℂ), ‖extM M η g u‖ ≤ Cη * ‖g‖)
    (j : ι) :
    ∃ Cj : ℝ, 0 ≤ Cj ∧ ∀ (g : C(↥M, ℂ)) (B : EndW V) (z : ↥(K j)),
      ‖pushContFun e A K hK_sub i hM hMs hη hη0 g B j z‖ ≤ Cj * (Cη * ‖g‖ * ‖B‖) := by
  obtain ⟨Cj, hCj0, hZij_src, hCj⟩ := pushCont_sc_bound e A K hk hK_sub i hM hMs j
  refine ⟨Cj, hCj0, fun g B z => ?_⟩
  change ‖push e A i (fun u => extM M η g u • B) j z.val‖ ≤ _
  by_cases hs : (e.chart j).symm z.val ∈ (e.chart i).symm '' M
  · have hzZ : z.val ∈ (e.chart j) '' (((e.chart j).symm '' K j) ∩ (e.chart i).symm '' M) :=
      ⟨(e.chart j).symm z.val, ⟨⟨z.val, z.2, rfl⟩, hs⟩, (e.chart j).right_inv (hK_sub j z.2)⟩
    have hz_src : z.val ∈ (coord' e i j).source := hZij_src hzZ
    have hloc := (myPushBy_local e A (fun c => c * star c) i
      (fun u => extM M η g u • B) j hz_src).eq_of_nhds
    change ‖myPushBy e A (fun c => c * star c) i (fun u => extM M η g u • B) j z.val‖ ≤ _
    rw [hloc, norm_smul]
    have hgauge_le (M₀ : EndV) :
        ‖gauge' e A i j z.val M₀‖ ≤
          (‖A.T i j ((e.chart j).symm z.val)‖ * ‖A.T j i ((e.chart j).symm z.val)‖) * ‖M₀‖ := by
      change ‖(A.T i j ((e.chart j).symm z.val)).comp (M₀.comp (A.T j i ((e.chart j).symm z.val)))‖ ≤ _
      calc ‖(A.T i j ((e.chart j).symm z.val)).comp (M₀.comp (A.T j i ((e.chart j).symm z.val)))‖
          ≤ ‖A.T i j ((e.chart j).symm z.val)‖ * ‖M₀.comp (A.T j i ((e.chart j).symm z.val))‖ :=
            (A.T i j _).opNorm_comp_le _
        _ ≤ ‖A.T i j ((e.chart j).symm z.val)‖ * (‖M₀‖ * ‖A.T j i ((e.chart j).symm z.val)‖) :=
            mul_le_mul_of_nonneg_left (M₀.opNorm_comp_le _) (norm_nonneg _)
        _ = (‖A.T i j ((e.chart j).symm z.val)‖ * ‖A.T j i ((e.chart j).symm z.val)‖) * ‖M₀‖ := by ring
    calc ‖deriv (coord' e i j) z.val * star (deriv (coord' e i j) z.val)‖ *
          ‖gauge' e A i j z.val (extM M η g (coord' e i j z.val) • B)‖
        ≤ ‖deriv (coord' e i j) z.val * star (deriv (coord' e i j) z.val)‖ *
            ((‖A.T i j ((e.chart j).symm z.val)‖ * ‖A.T j i ((e.chart j).symm z.val)‖) *
              ‖extM M η g (coord' e i j z.val) • (B : EndV)‖) :=
          mul_le_mul_of_nonneg_left (hgauge_le _) (norm_nonneg _)
      _ = (‖deriv (coord' e i j) z.val * star (deriv (coord' e i j) z.val)‖ *
            (‖A.T i j ((e.chart j).symm z.val)‖ * ‖A.T j i ((e.chart j).symm z.val)‖)) *
            ‖extM M η g (coord' e i j z.val) • (B : EndV)‖ := by ring
      _ ≤ Cj * (Cη * ‖g‖ * ‖B‖) := by
          refine mul_le_mul (hCj z.val hzZ) ?_ (norm_nonneg _) hCj0
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_right (hCη g _) (norm_nonneg _)
  · have h0 : push e A i (fun u => extM M η g u • (endWEquiv V).symm B) j z.val = 0 :=
      (myPushBy_away e A (fun c => c * star c) i (fun u => extM M η g u • (endWEquiv V).symm B)
        hM hMs (fun u hu => by rw [extM_eq_zero_of_notMem g hu, zero_smul]) j (hK_sub j z.2) hs).eq_of_nhds
    change ‖push e A i (fun u => extM M η g u • (endWEquiv V).symm B) j z.val‖ ≤ _
    rw [h0, norm_zero]
    positivity

private lemma pushCont_bound (e : CurveFrames O J) (A : Remak.Bundle O V)
    (K : ι → Set ℂ) (hk : ∀ i, IsCompact (K i)) (hK_sub : ∀ i, K i ⊆ (e.chart i).target)
    [∀ j, CompactSpace ↥(K j)]
    (i : ι) {M : Set ℂ} (hM : IsCompact M) [CompactSpace ↥M]
    (hMs : M ⊆ (e.chart i).target)
    {η : ℂ → ℝ} (hη : Continuous η) (hη0 : ∀ z ∉ M, η z = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : C(↥M, ℂ)) (B : EndW V),
      ‖pushContFun e A K hK_sub i hM hMs hη hη0 g B‖ ≤ C * ‖g‖ * ‖B‖ := by
  obtain ⟨Cη, hCη0, hCη⟩ := extM_norm_le hM hη hη0
  choose Cj hCj0 hCj using pushCont_bound_j e A K hk hK_sub i hM hMs hη hη0 hCη0 hCη
  let Cmax : ℝ := ∑ j : ι, Cj j
  have hCmax0 : 0 ≤ Cmax := Finset.sum_nonneg fun j _ => hCj0 j
  refine ⟨Cmax * Cη, mul_nonneg hCmax0 hCη0, fun g B => ?_⟩
  have hnn : 0 ≤ Cmax * Cη * ‖g‖ * ‖B‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg hCmax0 hCη0) (norm_nonneg g)) (norm_nonneg B)
  rw [pi_norm_le_iff_of_nonneg hnn]
  intro j
  rw [ContinuousMap.norm_le _ hnn]
  intro z
  have hle : Cj j ≤ Cmax := Finset.single_le_sum (fun k _ => hCj0 k) (Finset.mem_univ j)
  calc ‖pushContFun e A K hK_sub i hM hMs hη hη0 g B j z‖ ≤ Cj j * (Cη * ‖g‖ * ‖B‖) := hCj j g B z
    _ ≤ Cmax * (Cη * ‖g‖ * ‖B‖) := mul_le_mul_of_nonneg_right hle (by positivity)
    _ = Cmax * Cη * ‖g‖ * ‖B‖ := by ring

private def pushCont (e : CurveFrames O J) (A : Remak.Bundle O V)
    (K : ι → Set ℂ) (hk : ∀ i, IsCompact (K i)) (hK_sub : ∀ i, K i ⊆ (e.chart i).target)
    [∀ j, CompactSpace ↥(K j)]
    (i : ι) {M : Set ℂ} (hM : IsCompact M) [CompactSpace ↥M] (hMs : M ⊆ (e.chart i).target)
    {η : ℂ → ℝ} (hη : Continuous η) (hη0 : ∀ z ∉ M, η z = 0) :
    C(↥M, ℂ) →L[ℂ] (EndW V →L[ℂ] XSpace ι V K) :=
  let hbound := pushCont_bound e A K hk hK_sub i hM hMs hη hη0
  let C := hbound.choose
  have hC0 : 0 ≤ C := hbound.choose_spec.1
  have hC : ∀ (g : C(↥M, ℂ)) (B : EndW V),
      ‖pushContFun e A K hK_sub i hM hMs hη hη0 g B‖ ≤ C * ‖g‖ * ‖B‖ := hbound.choose_spec.2
  let mkLin : C(↥M, ℂ) →ₗ[ℂ] (EndW V →L[ℂ] XSpace ι V K) :=
    { toFun := fun g =>
        LinearMap.mkContinuous
          { toFun := pushContFun e A K hK_sub i hM hMs hη hη0 g
            map_add' := fun B₁ B₂ => by
              funext j; apply ContinuousMap.ext; intro z
              change push e A i (fun u => extM M η g u • ((endWEquiv V).symm B₁ + (endWEquiv V).symm B₂)) j z.val =
                (push e A i (fun u => extM M η g u • (endWEquiv V).symm B₁) +
                  push e A i (fun u => extM M η g u • (endWEquiv V).symm B₂)) j z.val
              rw [← push_add]
              congr 2; funext u; exact smul_add _ _ _
            map_smul' := fun c B => by
              funext j; apply ContinuousMap.ext; intro z
              change push e A i (fun u => extM M η g u • (c • (endWEquiv V).symm B)) j z.val =
                (c • push e A i (fun u => extM M η g u • (endWEquiv V).symm B)) j z.val
              rw [← push_smul]
              congr 2; funext u; exact smul_comm _ _ _ }
          (C * ‖g‖) (fun B => hC g B)
      map_add' := fun g₁ g₂ => by
        apply ContinuousLinearMap.ext; intro B
        funext j; apply ContinuousMap.ext; intro z
        change push e A i (fun u => extM M η (g₁ + g₂) u • (endWEquiv V).symm B) j z.val =
          (push e A i (fun u => extM M η g₁ u • (endWEquiv V).symm B) +
            push e A i (fun u => extM M η g₂ u • (endWEquiv V).symm B)) j z.val
        rw [← push_add]
        congr 2; funext u
        simp only [Pi.add_apply]
        unfold extM
        by_cases hu : u ∈ M
        · rw [dif_pos hu, dif_pos hu, dif_pos hu]
          simp only [ContinuousMap.add_apply, mul_add, add_smul]
        · rw [dif_neg hu, dif_neg hu, dif_neg hu]; simp
      map_smul' := fun c g => by
        apply ContinuousLinearMap.ext; intro B
        funext j; apply ContinuousMap.ext; intro z
        change push e A i (fun u => extM M η (c • g) u • (endWEquiv V).symm B) j z.val =
          (c • push e A i (fun u => extM M η g u • (endWEquiv V).symm B)) j z.val
        rw [← push_smul]
        congr 2; funext u
        simp only [Pi.smul_apply]
        unfold extM
        by_cases hu : u ∈ M
        · rw [dif_pos hu, dif_pos hu]
          simp only [ContinuousMap.smul_apply, smul_eq_mul, smul_smul]
          congr 1; ring
        · rw [dif_neg hu, dif_neg hu]; simp }
  mkLin.mkContinuous C fun g =>
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC0 (norm_nonneg g)) fun B => hC g B

private lemma extM_poleMap {M : Set ℂ} {η : ℂ → ℝ}
    (φ : ℂ → ℂ) (hφ : ContDiff ℝ ∞ φ) {w : ℂ} (hw : ∀ᶠ v in 𝓝 w, φ v = 1)
    (htM : tsupport φ ⊆ M) (hη_one : ∀ z ∈ tsupport φ, η z = 1) (u : ℂ) :
    extM M η (poleMap φ M w) u = pole φ w u := by
  by_cases hu : u ∈ tsupport φ
  · have huM : u ∈ M := htM hu
    rw [extM, dif_pos huM, hη_one u hu, Complex.ofReal_one, one_mul, poleMap_apply M hφ hw ⟨u, huM⟩]
  · have hp0 : pole φ w u = 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp fun h => hu (pole_tsupport φ w h)).eq_of_nhds
    rw [hp0]
    unfold extM
    split_ifs with huM
    · rw [poleMap_apply M hφ hw ⟨u, huM⟩, hp0, mul_zero]
    · rfl

private lemma pole_push_res (e : CurveFrames O J) (A : Remak.Bundle O V)
    (K : ι → Set ℂ) (hk : ∀ i, IsCompact (K i)) (hK_sub : ∀ i, K i ⊆ (e.chart i).target)
    [∀ j, CompactSpace ↥(K j)]
    {i : ι} {M : Set ℂ} (hM : IsCompact M) [CompactSpace ↥M] (hMs : M ⊆ (e.chart i).target)
    {η : ℂ → ℝ} (hη : Continuous η) (hη0 : ∀ z ∉ M, η z = 0)
    (φ : ℂ → ℂ) (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    (htφ : tsupport φ ⊆ (e.chart i).target) (htM : tsupport φ ⊆ M)
    (hη_one : ∀ z ∈ tsupport φ, η z = 1)
    {w : ℂ} (hw : ∀ᶠ v in 𝓝 w, φ v = 1) (B : EndW V) :
    pushCont e A K hk hK_sub i hM hMs hη hη0 (poleMap φ M w) B =
      resMap e A K hK_sub
        ⟨push e A i (fun u => pole φ w u • B),
          density_push e A _ i ((pole_smooth hφ hw).smul contDiff_const)
            (show HasCompactSupport ((fun c : ℂ => c • (B : EndV)) ∘ pole φ w) from
              (pole_compact hcφ w).comp_left (zero_smul ℂ (B : EndV)))
            ((closure_mono (Function.support_smul_subset_left _ _)).trans
              ((pole_tsupport φ w).trans htφ))⟩ := by
  funext j; apply ContinuousMap.ext; intro z
  change push e A i (fun u => extM M η (poleMap φ M w) u • B) j z.val =
    push e A i (fun u => pole φ w u • B) j z.val
  congr 2; funext u
  rw [extM_poleMap φ hφ hw htM hη_one u]

end KernelBridge

section MainSeparation

variable {S ι V : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [CompactSpace S] [T2Space S] [Fintype ι]
    {O : ι → Opens S} {J : ι → ι → S → ℂ →L[ℂ] ℂ}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

local notation "EndV" => V →L[ℂ] V
local notation "IC" => 𝓘(ℂ, ℂ)

private structure SepData (e : CurveFrames O J) where
  ρ : ι → S → ℂ
  hρ : ∀ i j, ContDiffOn ℝ ∞ (ρ i ∘ (e.chart j).symm) (e.chart j).target
  hρ_supp : ∀ i, tsupport (ρ i) ⊆ O i
  hρ_sum : ∀ s, ∑ i, ρ i s = 1
  χ : ι → ℂ → ℂ
  hχ : ∀ i, ContDiff ℝ ∞ (χ i)
  hcχ : ∀ i, HasCompactSupport (χ i)
  htχ : ∀ i, tsupport (χ i) ⊆ (e.chart i).target
  h1χ : ∀ i z, z ∈ (e.chart i) '' tsupport (ρ i) → ∀ᶠ w in 𝓝 z, χ i w = 1
  M : ι → Set ℂ
  η : ι → ℂ → ℝ
  hM : ∀ i, IsCompact (M i)
  hMs : ∀ i, M i ⊆ (e.chart i).target
  hη_sm : ∀ i, ContDiff ℝ ∞ (η i)
  hM_sub : ∀ i, tsupport (χ i) ⊆ M i
  hη0 : ∀ i z, z ∉ M i → η i z = 0
  hη1 : ∀ i z, z ∈ tsupport (χ i) → ∀ᶠ w in 𝓝 z, η i w = 1

private lemma exists_sepData (e : CurveFrames O J) (hcov : ∀ s, ∃ i, s ∈ O i) :
    Nonempty (SepData e) := by
  obtain ⟨ρ, hρ, hρ_supp, hρ_sum⟩ := curveScalarPartition e hcov
  obtain ⟨χ, hχ, hcχ, htχ, h1χ⟩ := curveScalarCutoff e ρ hρ_supp
  have hM_exists (i : ι) : ∃ M : Set ℂ, ∃ η : ℂ → ℝ,
      IsCompact M ∧ M ⊆ (e.chart i).target ∧ ContDiff ℝ ∞ η ∧
      tsupport (χ i) ⊆ M ∧ (∀ z ∉ M, η z = 0) ∧ ∀ z ∈ tsupport (χ i), ∀ᶠ w in 𝓝 z, η w = 1 := by
    obtain ⟨M, η, hM, hMs, hη, _, hη0, hη1⟩ :=
      planar_cutoff (hcχ i) (e.chart i).open_target (htχ i)
    have hsub : tsupport (χ i) ⊆ M := fun z hz => by
      by_contra hm
      have h1 : η z = 1 := mem_of_mem_nhds (hη1 z hz)
      have h0 : η z = 0 := hη0 z hm
      linarith
    exact ⟨M, η, hM, hMs, hη, hsub, hη0, hη1⟩
  choose M η hM hMs hη_sm hM_sub hη0 hη1 using hM_exists
  exact ⟨{
    ρ := ρ
    hρ := fun i j => hρ j i
    hρ_supp := hρ_supp
    hρ_sum := hρ_sum
    χ := χ
    hχ := hχ
    hcχ := hcχ
    htχ := htχ
    h1χ := h1χ
    M := M
    η := η
    hM := hM
    hMs := hMs
    hη_sm := hη_sm
    hM_sub := hM_sub
    hη0 := hη0
    hη1 := hη1 }⟩

private def sepK (e : CurveFrames O J) (D : SepData e) (i : ι) : Set ℂ :=
  (e.chart i) '' tsupport (D.ρ i)

private lemma sepK_compact (e : CurveFrames O J) (D : SepData e) (i : ι) :
    IsCompact (sepK e D i) :=
  (isClosed_tsupport (D.ρ i)).isCompact.image_of_continuousOn
    ((e.chart i).continuousOn.mono fun _ h => e.mem (D.hρ_supp i h))

private lemma sepK_sub (e : CurveFrames O J) (D : SepData e) (i : ι) :
    sepK e D i ⊆ (e.chart i).target := by
  rintro _ ⟨s, hs, rfl⟩
  exact (e.chart i).map_source (e.mem (D.hρ_supp i hs))

private def sepRho (e : CurveFrames O J) (D : SepData e) (i : ι) (u : ℂ) : ℂ :=
  if u ∈ (e.chart i).target then D.ρ i ((e.chart i).symm u) else 0

private lemma sepRho_zero (e : CurveFrames O J) (D : SepData e) (i : ι) (u : ℂ)
    (hu : u ∉ sepK e D i) : sepRho e D i u = 0 := by
  dsimp only [sepRho]
  split_ifs with hut
  · by_contra hn
    apply hu
    refine ⟨(e.chart i).symm u,
      subset_closure (show (e.chart i).symm u ∈ Function.support (D.ρ i) from hn), ?_⟩
    exact (e.chart i).right_inv hut
  · rfl

private lemma sepRho_smooth (e : CurveFrames O J) (D : SepData e) (i : ι) :
    ContDiff ℝ ∞ (sepRho e D i) := by
  rw [contDiff_iff_contDiffAt]
  intro u
  by_cases hu : u ∈ (e.chart i).target
  · apply ((D.hρ i i).contDiffAt ((e.chart i).open_target.mem_nhds hu)).congr_of_eventuallyEq
    filter_upwards [(e.chart i).open_target.mem_nhds hu] with w hw
    exact if_pos hw
  · have huk : u ∉ sepK e D i := fun h => hu (sepK_sub e D i h)
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [(sepK_compact e D i).isClosed.isOpen_compl.mem_nhds huk] with w hw
    exact sepRho_zero e D i w hw

private def cutExt (e : CurveFrames O J) (D : SepData e)
    (x : XSpace ι V (sepK e D)) (i : ι) (u : ℂ) : EndV :=
  if hu : u ∈ sepK e D i then sepRho e D i u • (endWEquiv V).symm (x i ⟨u, hu⟩) else 0

private lemma cutExt_cont (e : CurveFrames O J) (D : SepData e)
    (x : XSpace ι V (sepK e D)) (i : ι) : Continuous (cutExt e D x i) :=
  continuous_mul_cutoff_subtype (sepK_compact e D i) (sepRho e D i)
    (sepRho_smooth e D i).continuous (sepRho_zero e D i)
    ⟨fun z => (endWEquiv V).symm (x i z), (endWEquiv V).symm.continuous.comp (x i).continuous⟩

private lemma cutExt_supp (e : CurveFrames O J) (D : SepData e)
    (x : XSpace ι V (sepK e D)) (i : ι) :
    HasCompactSupport (cutExt e D x i) ∧ tsupport (cutExt e D x i) ⊆ sepK e D i :=
  hasCompactSupport_of_subset_compact (sepK_compact e D i) (fun _ hu => dif_neg hu)

private lemma cutExt_one (e : CurveFrames O J) (D : SepData e)
    (x : XSpace ι V (sepK e D)) (i : ι) :
    ∀ u ∈ tsupport (cutExt e D x i), ∀ᶠ w in 𝓝 u, D.χ i w = 1 :=
  fun u hu => D.h1χ i u ((cutExt_supp e D x i).2 hu)

private lemma corr_reg (e : CurveFrames O J) (D : SepData e)
    (x : XSpace ι V (sepK e D)) (i : ι) :
    ContDiff ℝ ∞ (correction (D.χ i) (cutExt e D x i)) ∧
    HasCompactSupport (correction (D.χ i) (cutExt e D x i)) ∧
    tsupport (correction (D.χ i) (cutExt e D x i)) ⊆ (e.chart i).target := by
  obtain ⟨hsm, hcp⟩ := correction_smooth (cutExt_cont e D x i) (cutExt_supp e D x i).1
    (D.hχ i) (D.hcχ i) (cutExt_one e D x i)
  refine ⟨hsm, hcp, (closure_minimal (fun u hu => by
    by_contra hn
    apply hu
    have h0 : fderiv ℝ (D.χ i) u = 0 := by
      have hev : D.χ i =ᶠ[𝓝 u] fun _ => (0 : ℂ) := notMem_tsupport_iff_eventuallyEq.mp hn
      exact hev.fderiv_eq.trans (fderiv_const_apply (0 : ℂ))
    simp [correction, dbar, antiPart_apply, h0]) (isClosed_tsupport (D.χ i))).trans (D.htχ i)⟩

private def smoothR (e : CurveFrames O J) (A : Remak.Bundle O V) (D : SepData e) :
    XSpace ι V (sepK e D) →ₗ[ℂ] densitySubmodule e A where
  toFun x := ∑ i : ι, ⟨push e A i (correction (D.χ i) (cutExt e D x i)),
    density_push e A _ i (corr_reg e D x i).1 (corr_reg e D x i).2.1 (corr_reg e D x i).2.2⟩
  map_add' x₁ x₂ := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, Submodule.coe_add]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← push_add]
    congr 1; funext u
    unfold correction solve
    have hcut_add : cutExt e D (x₁ + x₂) i = cutExt e D x₁ i + cutExt e D x₂ i := by
      funext w; simp only [Pi.add_apply]; unfold cutExt; by_cases hw : w ∈ sepK e D i
      · rw [dif_pos hw, dif_pos hw, dif_pos hw]
        simp only [Pi.add_apply, ContinuousMap.add_apply, map_add, smul_add]
      · rw [dif_neg hw, dif_neg hw, dif_neg hw]; simp
    rw [hcut_add]
    have hi₁ := solve_integrable (cutExt_cont e D x₁ i) (cutExt_supp e D x₁ i).1 u
    have hi₂ := solve_integrable (cutExt_cont e D x₂ i) (cutExt_supp e D x₂ i).1 u
    change -(dbar (D.χ i) u 1) • (∫ w, cauchyKernel (u - w) • (cutExt e D x₁ i w + cutExt e D x₂ i w)) = _
    simp_rw [smul_add]
    rw [integral_add hi₁ hi₂, smul_add]
    rfl
  map_smul' c x := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, SetLike.val_smul, RingHom.id_apply]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← push_smul]
    congr 1; funext u
    unfold correction solve
    have hcut_smul : cutExt e D (c • x) i = c • cutExt e D x i := by
      funext w; simp only [Pi.smul_apply]; unfold cutExt; by_cases hw : w ∈ sepK e D i
      · rw [dif_pos hw, dif_pos hw]
        simp only [Pi.smul_apply, ContinuousMap.smul_apply, map_smul]
        exact smul_comm _ _ _
      · rw [dif_neg hw, dif_neg hw]; simp
    rw [hcut_smul]
    change -(dbar (D.χ i) u 1) • (∫ w, cauchyKernel (u - w) • (c • cutExt e D x i w)) = _
    have hswap : (fun w => cauchyKernel (u - w) • (c • cutExt e D x i w)) =
        fun w => c • (cauchyKernel (u - w) • cutExt e D x i w) := by
      funext w; exact smul_comm _ _ _
    rw [hswap, integral_smul, smul_comm]
    rfl

private lemma sub_smoothR_res_mem (e : CurveFrames O J) (A : Remak.Bundle O V) (D : SepData e)
    (y₀ : densitySubmodule e A) :
    y₀ - smoothR e A D (resMap e A (sepK e D) (sepK_sub e D) y₀) ∈ exactSubmodule e A := by
  let resy := resMap e A (sepK e D) (sepK_sub e D) y₀
  have hsm (i : ι) : ContDiff ℝ ∞ (cutExt e D resy i) := by
    rw [contDiff_iff_contDiffAt]
    intro u
    by_cases hu : u ∈ (e.chart i).target
    · have hsm' : ContDiffAt ℝ ∞ (fun w => sepRho e D i w • y₀.1 i w) u :=
        (sepRho_smooth e D i).contDiffAt.smul ((y₀.2.1 i).contDiffAt ((e.chart i).open_target.mem_nhds hu))
      apply hsm'.congr_of_eventuallyEq
      filter_upwards [(e.chart i).open_target.mem_nhds hu] with w _
      unfold cutExt
      by_cases hwK : w ∈ sepK e D i
      · rw [dif_pos hwK]; rfl
      · rw [dif_neg hwK, sepRho_zero e D i w hwK, zero_smul]
    · have huk : u ∉ sepK e D i := fun h => hu (sepK_sub e D i h)
      apply (contDiffAt_const (c := (0 : EndV))).congr_of_eventuallyEq
      filter_upwards [(sepK_compact e D i).isClosed.isOpen_compl.mem_nhds huk] with w hw
      exact dif_neg hw
  have h_prim (i : ι) : ExactDensity e A
      (push e A i (fun u => cutExt e D resy i u - correction (D.χ i) (cutExt e D resy i) u)) := by
    let g := fun u => D.χ i u • solve (cutExt e D resy i) u
    have hg_sm : ContDiff ℝ ∞ g :=
      (D.hχ i).smul (solve_smooth (hsm i) (cutExt_supp e D resy i).1)
    have hg_supp : HasCompactSupport g ∧ tsupport g ⊆ (e.chart i).target := by
      have hts : tsupport g ⊆ tsupport (D.χ i) :=
        closure_minimal (fun u hu => subset_closure fun h0 => hu (by simp [g, h0])) (isClosed_tsupport _)
      exact ⟨(D.hcχ i).of_isClosed_subset (isClosed_tsupport g) hts, hts.trans (D.htχ i)⟩
    have hd_eq : (fun u => cutExt e D resy i u - correction (D.χ i) (cutExt e D resy i) u) =
        fun u => dbar g u 1 := by
      funext u
      exact (correction_dbar (hsm i) (cutExt_supp e D resy i).1 (D.hχ i) (cutExt_one e D resy i) u).symm
    rw [hd_eq]
    exact exact_push e A g i hg_sm hg_supp.1 hg_supp.2
  let p_sum : densitySubmodule e A :=
    ∑ i : ι, ⟨push e A i (fun u => cutExt e D resy i u - correction (D.χ i) (cutExt e D resy i) u),
      density_push e A _ i ((hsm i).sub (corr_reg e D resy i).1)
        ((cutExt_supp e D resy i).1.sub (corr_reg e D resy i).2.1)
        ((closure_mono (Function.support_sub _ _)).trans
          (closure_union.subset.trans
            (Set.union_subset ((cutExt_supp e D resy i).2.trans (sepK_sub e D i))
              (corr_reg e D resy i).2.2)))⟩
  have hp_exact : p_sum ∈ exactSubmodule e A :=
    Submodule.sum_mem (exactSubmodule e A) fun i _ => h_prim i
  have hdiff_exact : (y₀ - smoothR e A D resy) - p_sum ∈ exactSubmodule e A := by
    apply exact_of_eqOn_target
    intro j w hw
    have h_lhs : ((y₀ - smoothR e A D resy) - p_sum).1 j w =
        y₀.1 j w - ∑ i : ι, push e A i (cutExt e D resy i) j w := by
      simp only [Submodule.coe_sub, Pi.sub_apply, smoothR, p_sum, LinearMap.coe_mk, AddHom.coe_mk,
        Submodule.coe_sum, Finset.sum_apply]
      have heq_sum : (∑ i : ι, push e A i (fun u => cutExt e D resy i u -
          correction (D.χ i) (cutExt e D resy i) u) j w) =
          (∑ i : ι, push e A i (cutExt e D resy i) j w) -
          (∑ i : ι, push e A i (correction (D.χ i) (cutExt e D resy i)) j w) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact congrFun (congrFun (push_sub e A i (cutExt e D resy i) (correction (D.χ i) (cutExt e D resy i))) j) w
      rw [heq_sum]; abel
    rw [h_lhs, sub_eq_zero]
    let s := (e.chart j).symm w
    have hsj : s ∈ O j := by
      change s ∈ (O j : Set S); rw [← e.source]; exact (e.chart j).map_target hw
    have hws : e.chart j s = w := (e.chart j).right_inv hw
    have h_term (i : ι) : push e A i (cutExt e D resy i) j w = D.ρ i s • y₀.1 j w := by
      by_cases hsi : s ∈ O i
      · rw [← hws, push_chart e A i _ j hsi hsj]
        have hcut_val : cutExt e D resy i (e.chart i s) = D.ρ i s • y₀.1 i (e.chart i s) := by
          by_cases hK : e.chart i s ∈ sepK e D i
          · rw [cutExt, dif_pos hK, sepRho, if_pos ((e.chart i).map_source (e.mem hsi)),
              (e.chart i).left_inv (e.mem hsi)]
            rfl
          · rw [cutExt, dif_neg hK]
            have hρ0 : D.ρ i s = 0 := by
              by_contra hn
              exact hK ⟨s, subset_closure (show s ∈ Function.support (D.ρ i) from hn), rfl⟩
            rw [hρ0, zero_smul]
        rw [hcut_val]
        have hy := y₀.2.2 j i s hsj hsi
        ext v
        simp only [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, smul_apply,
          ContinuousLinearMap.comp_apply, map_smul, ← hy, hws, smul_comm]
      · rw [push_eq_zero_of_not e A i _ j w (Or.inr hsi)]
        have hρ0 : D.ρ i s = 0 := by
          by_contra hn
          exact hsi (D.hρ_supp i (subset_closure (show s ∈ Function.support (D.ρ i) from hn)))
        rw [hρ0, zero_smul]
    simp_rw [h_term, ← Finset.sum_smul, D.hρ_sum s, one_smul]
  simpa only [sub_add_cancel] using (exactSubmodule e A).add_mem hdiff_exact hp_exact

private def sepPhi (e : CurveFrames O J) (A : Remak.Bundle O V) (D : SepData e)
    [∀ k, CompactSpace ↥(sepK e D k)] [∀ k, CompactSpace ↥(D.M k)] (i : ι) :
    C(↥(D.M i), ℂ) →L[ℂ] (EndW V →L[ℂ] XSpace ι V (sepK e D)) :=
  pushCont e A (sepK e D) (sepK_compact e D) (sepK_sub e D) i
    (D.hM i) (D.hMs i) (D.hη_sm i).continuous (D.hη0 i)

private def sepKernel (e : CurveFrames O J) (A : Remak.Bundle O V) (D : SepData e)
    [∀ k, CompactSpace ↥(sepK e D k)] [∀ k, CompactSpace ↥(D.M k)]
    (i : ι) (w : ℂ) : EndW V →L[ℂ] XSpace ι V (sepK e D) :=
  sepRho e D i w • sepPhi e A D i (poleMap (D.χ i) (D.M i) w)

private lemma sepKernel_cont (e : CurveFrames O J) (A : Remak.Bundle O V) (D : SepData e)
    [∀ k, CompactSpace ↥(sepK e D k)] [∀ k, CompactSpace ↥(D.M k)]
    (i : ι) : ContinuousOn (sepKernel e A D i) (sepK e D i) := by
  intro w hw
  have hp : ContinuousAt (poleMap (D.χ i) (D.M i)) w :=
    (poleMap_holomorphic (D.M i) (D.hχ i) (D.h1χ i w hw)).continuousAt
  exact ((sepRho_smooth e D i).continuous.continuousAt.smul
    ((sepPhi e A D i).continuous.continuousAt.comp hp)).continuousWithinAt

private def sepVal (e : CurveFrames O J) (D : SepData e)
    (x : XSpace ι V (sepK e D)) (i : ι) (w : ℂ) : EndW V :=
  if hw : w ∈ sepK e D i then x i ⟨w, hw⟩ else 0

private lemma sepVal_cont (e : CurveFrames O J) (D : SepData e)
    (x : XSpace ι V (sepK e D)) (i : ι) : ContinuousOn (sepVal e D x i) (sepK e D i) := by
  rw [continuousOn_iff_continuous_restrict]
  exact (x i).continuous.congr fun ⟨w, hw⟩ => by
    change x i ⟨w, hw⟩ = sepVal e D x i w
    dsimp only [sepVal]
    rw [dif_pos hw]

private lemma sepVal_norm (e : CurveFrames O J) (D : SepData e)
    [∀ k, CompactSpace ↥(sepK e D k)]
    (x : XSpace ι V (sepK e D)) (i : ι) (w : ℂ) (hw : w ∈ sepK e D i) :
    ‖sepVal e D x i w‖ ≤ ‖x‖ := by
  dsimp only [sepVal]
  rw [dif_pos hw]
  exact ((x i).norm_coe_le_norm ⟨w, hw⟩).trans (norm_le_pi_norm x i)

private lemma compactT_eq (e : CurveFrames O J) (A : Remak.Bundle O V) (D : SepData e)
    [∀ k, CompactSpace ↥(sepK e D k)] [∀ k, CompactSpace ↥(D.M k)]
    [CompleteSpace V] (x : XSpace ι V (sepK e D)) :
    (resMap e A (sepK e D) (sepK_sub e D)).comp (smoothR e A D) x =
      ∑ i, ∫ w in sepK e D i, sepKernel e A D i w (sepVal e D x i w) := by
  funext j; apply ContinuousMap.ext; intro z
  apply (endWEquiv V).symm.injective
  let ev : XSpace ι V (sepK e D) →L[ℂ] EndV :=
    (endWEquiv V).symm.toContinuousLinearMap.comp
      ((ContinuousMap.evalCLM ℂ z).comp (ContinuousLinearMap.proj (R := ℂ) j))
  change (smoothR e A D x).1 j z.val =
    ev (∑ i, ∫ w in sepK e D i, sepKernel e A D i w (sepVal e D x i w))
  rw [map_sum]
  simp only [smoothR, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hint : IntegrableOn (fun w => sepKernel e A D i w (sepVal e D x i w)) (sepK e D i) :=
    ((sepKernel_cont e A D i).clm_apply (sepVal_cont e D x i)).integrableOn_compact
      (sepK_compact e D i)
  rw [← ev.integral_comp_comm hint]
  have h_pt (w : ℂ) (hw : w ∈ sepK e D i) :
      ev (sepKernel e A D i w (sepVal e D x i w)) =
        push e A i (fun u => pole (D.χ i) w u • cutExt e D x i w) j z.val := by
    have hpole := pole_push_res e A (sepK e D) (sepK_compact e D) (sepK_sub e D)
      (D.hM i) (D.hMs i) (D.hη_sm i).continuous (D.hη0 i)
      (D.χ i) (D.hχ i) (D.hcχ i) (D.htχ i) (D.hM_sub i)
      (fun u hu => mem_of_mem_nhds (D.hη1 i u hu)) (D.h1χ i w hw) (sepVal e D x i w)
    have hres := congrArg (fun X0 : XSpace ι V (sepK e D) => ev (sepRho e D i w • X0)) hpole
    change ev (sepKernel e A D i w (sepVal e D x i w)) =
      sepRho e D i w • push e A i (fun u => pole (D.χ i) w u • (endWEquiv V).symm (sepVal e D x i w)) j z.val at hres
    rw [hres]
    change (sepRho e D i w • push e A i (fun u => pole (D.χ i) w u • (endWEquiv V).symm (sepVal e D x i w))) j z.val = _
    rw [← push_smul]
    congr 2; funext u
    change sepRho e D i w • (pole (D.χ i) w u • (endWEquiv V).symm (sepVal e D x i w)) =
      pole (D.χ i) w u • cutExt e D x i w
    rw [smul_comm]
    congr 1
    dsimp only [sepVal, cutExt]
    rw [dif_pos hw, dif_pos hw]
  rw [setIntegral_congr_fun (sepK_compact e D i).measurableSet h_pt]
  let s := (e.chart j).symm z.val
  have hzj : z.val ∈ (e.chart j).target := sepK_sub e D j z.2
  have hsj : s ∈ O j := by
    change s ∈ (O j : Set S); rw [← e.source]; exact (e.chart j).map_target hzj
  have hzs : e.chart j s = z.val := (e.chart j).right_inv hzj
  by_cases hsi : s ∈ O i
  · let u := e.chart i s
    let Pij : EndV →L[ℂ] EndV :=
      (J j i s 1 * star (J j i s 1)) • myTransport A i j s
    have hP (w : ℂ) :
        push e A i (fun t => pole (D.χ i) w t • cutExt e D x i w) j z.val =
          Pij (pole (D.χ i) w u • cutExt e D x i w) := by
      rw [← hzs, push_chart e A i _ j hsi hsj]; rfl
    simp_rw [hP]
    have hp_cont : ContinuousOn (fun w => pole (D.χ i) w u) (sepK e D i) := by
      by_cases hu : u ∈ tsupport (D.χ i)
      · have huM : u ∈ D.M i := D.hM_sub i hu
        intro w hw
        have hev : ContinuousAt (fun t => (poleMap (D.χ i) (D.M i) t) ⟨u, huM⟩) w :=
          (ContinuousMap.evalCLM ℂ (⟨u, huM⟩ : ↥(D.M i))).continuous.continuousAt.comp
            (poleMap_holomorphic (D.M i) (D.hχ i) (D.h1χ i w hw)).continuousAt
        have hwt : ∀ t ∈ sepK e D i, pole (D.χ i) t u = poleMap (D.χ i) (D.M i) t ⟨u, huM⟩ :=
          fun t ht => (poleMap_apply (D.M i) (D.hχ i) (D.h1χ i t ht) ⟨u, huM⟩).symm
        exact hev.continuousWithinAt.congr hwt (hwt w hw)
      · have h0 : ∀ w, pole (D.χ i) w u = 0 := fun w => by
          by_contra hn
          exact hu (pole_tsupport (D.χ i) w (subset_closure (show u ∈ Function.support (pole (D.χ i) w) from hn)))
        simp_rw [h0]
        exact continuousOn_const
    have hint_in : IntegrableOn (fun w => pole (D.χ i) w u • cutExt e D x i w) (sepK e D i) :=
      (hp_cont.smul (cutExt_cont e D x i).continuousOn).integrableOn_compact (sepK_compact e D i)
    rw [Pij.integral_comp_comm hint_in]
    have h_all : (∫ w in sepK e D i, pole (D.χ i) w u • cutExt e D x i w) =
        ∫ w, pole (D.χ i) w u • cutExt e D x i w := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro w hw
      have hcw : cutExt e D x i w = 0 := dif_neg hw
      rw [hcw, smul_zero]
    rw [h_all, ← correction_integral (D.χ i) (cutExt e D x i) u, ← hzs, push_chart e A i _ j hsi hsj]
    rfl
  · have h0 : ∀ w, push e A i (fun t => pole (D.χ i) w t • cutExt e D x i w) j z.val = 0 :=
      fun w => push_eq_zero_of_not e A i _ j z.val (Or.inr hsi)
    simp_rw [h0, integral_zero]
    exact push_eq_zero_of_not e A i _ j z.val (Or.inr hsi)

private def mkPole (e : CurveFrames O J) (A : Remak.Bundle O V)
    (i : ι) (φ : ℂ → ℂ) (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    (htφ : tsupport φ ⊆ (e.chart i).target) (w : ℂ) (hw : ∀ᶠ u in 𝓝 w, φ u = 1) (B : EndV) :
    densitySubmodule e A :=
  ⟨push e A i (fun u => pole φ w u • B),
    density_push e A _ i ((pole_smooth hφ hw).smul contDiff_const)
      (show HasCompactSupport ((fun c : ℂ => c • B) ∘ pole φ w) from
        (pole_compact hcφ w).comp_left (zero_smul ℂ B))
      ((closure_mono (Function.support_smul_subset_left _ _)).trans
        ((pole_tsupport φ w).trans htφ))⟩

private lemma mkPole_add (e : CurveFrames O J) (A : Remak.Bundle O V)
    (i : ι) (φ : ℂ → ℂ) (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    (htφ : tsupport φ ⊆ (e.chart i).target) (w : ℂ) (hw : ∀ᶠ u in 𝓝 w, φ u = 1) (B₁ B₂ : EndV) :
    mkPole e A i φ hφ hcφ htφ w hw (B₁ + B₂) =
      mkPole e A i φ hφ hcφ htφ w hw B₁ + mkPole e A i φ hφ hcφ htφ w hw B₂ := by
  apply Subtype.ext
  change push e A i (fun u => pole φ w u • (B₁ + B₂)) =
    push e A i (fun u => pole φ w u • B₁) + push e A i (fun u => pole φ w u • B₂)
  rw [← push_add]; congr 1; funext u; ext v₀; simp [smul_add]

private lemma mkPole_smul (e : CurveFrames O J) (A : Remak.Bundle O V)
    (i : ι) (φ : ℂ → ℂ) (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    (htφ : tsupport φ ⊆ (e.chart i).target) (w : ℂ) (hw : ∀ᶠ u in 𝓝 w, φ u = 1) (c : ℂ) (B : EndV) :
    mkPole e A i φ hφ hcφ htφ w hw (c • B) =
      c • mkPole e A i φ hφ hcφ htφ w hw B := by
  apply Subtype.ext
  change push e A i (fun u => pole φ w u • (c • B)) =
    c • push e A i (fun u => pole φ w u • B)
  rw [← push_smul]; congr 1; funext u; ext v₀
  simp only [Pi.smul_apply, smul_apply]; exact smul_comm _ _ _

private lemma localCutoffExists (e : CurveFrames O J) (i : ι) (s : S) (hs : s ∈ O i) :
    ∃ φ : ℂ → ℂ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ (e.chart i).target ∧ ∀ᶠ u in 𝓝 (e.chart i s), φ u = 1 := by
  obtain ⟨L, φ, hL, hLs, hφ, _, hφ0, hφ1⟩ :=
    planar_cutoff isCompact_singleton (e.chart i).open_target
      (Set.singleton_subset_iff.mpr ((e.chart i).map_source (e.mem hs)))
  have ht : tsupport (fun u => (φ u : ℂ)) ⊆ L :=
    closure_minimal (fun u hu => by_contra fun hn => hu (by simp [hφ0 u hn])) hL.isClosed
  exact ⟨fun u => (φ u : ℂ), Complex.ofRealCLM.contDiff.comp hφ,
    hL.of_isClosed_subset (isClosed_tsupport _) ht, ht.trans hLs,
    (hφ1 (e.chart i s) rfl).mono fun u hu => by simp [hu]⟩

private def evalLambda (e : CurveFrames O J) (A : Remak.Bundle O V)
    (f : densitySubmodule e A →ₗ[ℂ] ℂ)
    (i : ι) (s : S) (hs : s ∈ O i) : EndV →L[ℂ] ℂ :=
  let hlc := localCutoffExists e i s hs
  let φ := hlc.choose
  let hφ := hlc.choose_spec
  LinearMap.toContinuousLinearMap
    { toFun := fun B => f (mkPole e A i φ hφ.1 hφ.2.1 hφ.2.2.1 (e.chart i s) hφ.2.2.2 B)
      map_add' := fun B₁ B₂ => by
        rw [mkPole_add, map_add]
      map_smul' := fun c B => by
        rw [mkPole_smul, map_smul]; rfl }

private lemma evalLambda_eq (e : CurveFrames O J) (A : Remak.Bundle O V)
    (f : densitySubmodule e A →ₗ[ℂ] ℂ) (hker : ∀ d ∈ exactSubmodule e A, f d = 0)
    (i : ι) (s : S) (hs : s ∈ O i)
    (φ : ℂ → ℂ) (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    (htφ : tsupport φ ⊆ (e.chart i).target) (hw : ∀ᶠ u in 𝓝 (e.chart i s), φ u = 1)
    (B : EndV) :
    evalLambda e A f i s hs B = f (mkPole e A i φ hφ hcφ htφ (e.chart i s) hw B) := by
  let hlc := localCutoffExists e i s hs
  let φ₀ := hlc.choose
  let hφ₀ := hlc.choose_spec
  have hz := hker (mkPole e A i φ₀ hφ₀.1 hφ₀.2.1 hφ₀.2.2.1 (e.chart i s) hφ₀.2.2.2 B -
      mkPole e A i φ hφ hcφ htφ (e.chart i s) hw B)
    (pole_cutoff_exact e A hφ₀.1 hφ₀.2.1 hφ₀.2.2.1 hφ₀.2.2.2 hφ hcφ htφ hw B)
  rwa [map_sub, sub_eq_zero] at hz

private def endMat (e : CurveFrames O J) (A : Remak.Bundle O V)
    (f : densitySubmodule e A →ₗ[ℂ] ℂ) (i : ι) (s : S) : EndV :=
  if hs : s ∈ O i then traceEquiv.symm (evalLambda e A f i s hs) else 0

private lemma endMat_hol (e : CurveFrames O J) (A : Remak.Bundle O V) (D : SepData e)
    [∀ k, CompactSpace ↥(sepK e D k)]
    (f : densitySubmodule e A →ₗ[ℂ] ℂ) (F : XSpace ι V (sepK e D) →L[ℂ] ℂ)
    (hker : ∀ d ∈ exactSubmodule e A, f d = 0)
    (hF_eq : ∀ x, F x = f (smoothR e A D x)) :
    ∀ i, MDifferentiableOn IC 𝓘(ℂ, EndV) (endMat e A f i) (O i) := by
  have hF_res (y₀ : densitySubmodule e A) : F (resMap e A (sepK e D) (sepK_sub e D) y₀) = f y₀ := by
    have hmem : y₀ - smoothR e A D (resMap e A (sepK e D) (sepK_sub e D) y₀) ∈ exactSubmodule e A :=
      sub_smoothR_res_mem e A D y₀
    have hz : f (y₀ - smoothR e A D (resMap e A (sepK e D) (sepK_sub e D) y₀)) = 0 := hker _ hmem
    rw [map_sub, sub_eq_zero] at hz
    rw [hF_eq, ← hz]
  intro i s₀ hs₀
  let w₀ := e.chart i s₀
  have hw₀ : w₀ ∈ (e.chart i).target := (e.chart i).map_source (e.mem hs₀)
  obtain ⟨L₀, φ₀, hL₀, hL₀s, hφ₀, _, hφ₀0, hφ₀1⟩ :=
    planar_cutoff isCompact_singleton (e.chart i).open_target (Set.singleton_subset_iff.mpr hw₀)
  let φ : ℂ → ℂ := fun u => (φ₀ u : ℂ)
  have hφ : ContDiff ℝ ∞ φ := Complex.ofRealCLM.contDiff.comp hφ₀
  have htφ : tsupport φ ⊆ L₀ :=
    closure_minimal (fun u hu => by_contra fun hn => hu (by simp [φ, hφ₀0 u hn])) hL₀.isClosed
  have hcφ : HasCompactSupport φ := hL₀.of_isClosed_subset (isClosed_tsupport _) htφ
  have hts : tsupport φ ⊆ (e.chart i).target := htφ.trans hL₀s
  obtain ⟨M₀, η₀, hM₀, hM₀s, hη₀, _, hη₀0, hη₀1⟩ :=
    planar_cutoff hcφ (e.chart i).open_target hts
  have hM₀_sub : tsupport φ ⊆ M₀ := fun u hu => by
    by_contra hm
    have h1 : η₀ u = 1 := mem_of_mem_nhds (hη₀1 u hu)
    have h0 : η₀ u = 0 := hη₀0 u hm
    linarith
  letI : CompactSpace ↥(M₀) := isCompact_iff_compactSpace.mp hM₀
  let Ψ : C(↥M₀, ℂ) →L[ℂ] (EndW V →L[ℂ] ℂ) :=
    ((ContinuousLinearMap.compL ℂ (EndW V) (XSpace ι V (sepK e D)) ℂ) F).comp
      (pushCont e A (sepK e D) (sepK_compact e D) (sepK_sub e D) i hM₀ hM₀s hη₀.continuous hη₀0)
  have hφ_nhds : ∀ᶠ w in 𝓝 w₀, (∀ᶠ u in 𝓝 w, φ u = 1) := by
    have h1 : (fun u => φ u) =ᶠ[𝓝 w₀] fun _ => (1 : ℂ) :=
      (hφ₀1 w₀ rfl).mono fun u hu => by simp [φ, hu]
    exact h1.eventuallyEq_nhds
  have hΨ_hol : DifferentiableAt ℂ (fun w => traceInvW (Ψ (poleMap φ M₀ w))) w₀ :=
    (traceInvW (V := V)).differentiableAt.comp w₀
      (Ψ.differentiableAt.comp w₀ (poleMap_holomorphic M₀ hφ (hφ_nhds.self_of_nhds)))
  have h_eq_nhds : (endMat e A f i ∘ (e.chart i).symm) =ᶠ[𝓝 w₀]
      fun w => traceInvW (Ψ (poleMap φ M₀ w)) := by
    filter_upwards [(e.chart i).open_target.mem_nhds hw₀, hφ_nhds] with w hw hwu
    have hsw : (e.chart i).symm w ∈ O i := by
      change _ ∈ (O i : Set S); rw [← e.source]; exact (e.chart i).map_target hw
    have hwc : e.chart i ((e.chart i).symm w) = w := (e.chart i).right_inv hw
    change (if hs : (e.chart i).symm w ∈ O i then
      traceEquiv.symm (evalLambda e A f i ((e.chart i).symm w) hs) else 0) =
      traceEquiv.symm ((Ψ (poleMap φ M₀ w)).comp (endWEquiv V).toContinuousLinearMap)
    rw [dif_pos hsw]
    congr 1
    ext B
    have h_ev := evalLambda_eq e A f hker i ((e.chart i).symm w) hsw φ hφ hcφ hts
      (by rw [hwc]; exact hwu) B
    have hpr := pole_push_res e A (sepK e D) (sepK_compact e D) (sepK_sub e D)
      hM₀ hM₀s hη₀.continuous hη₀0 φ hφ hcφ hts
      hM₀_sub (fun u hu => mem_of_mem_nhds (hη₀1 u hu)) hwu (endWEquiv V B)
    have hpr' := congrArg F hpr
    have hmk : mkPole e A i φ hφ hcφ hts (e.chart i ((e.chart i).symm w)) (by rw [hwc]; exact hwu) B =
        mkPole e A i φ hφ hcφ hts w hwu B := by
      apply Subtype.ext; dsimp only [mkPole]; congr 1; funext u; rw [hwc]
    change evalLambda e A f i ((e.chart i).symm w) hsw B =
      F (pushCont e A (sepK e D) (sepK_compact e D) (sepK_sub e D) i hM₀ hM₀s hη₀.continuous hη₀0
        (poleMap φ M₀ w) (endWEquiv V B))
    rw [h_ev, hmk, ← hF_res]
    exact hpr'.symm
  have h_diff_chart : DifferentiableAt ℂ (endMat e A f i ∘ (e.chart i).symm) w₀ :=
    hΨ_hol.congr_of_eventuallyEq h_eq_nhds
  have h_comp : MDifferentiableAt IC 𝓘(ℂ, EndV) ((endMat e A f i ∘ (e.chart i).symm) ∘ e.chart i) s₀ :=
    (mdifferentiableAt_iff_differentiableAt.mpr h_diff_chart).comp s₀
      ((e.hol i).mdifferentiableAt ((O i).isOpen.mem_nhds hs₀))
  have h_id : ((endMat e A f i ∘ (e.chart i).symm) ∘ e.chart i) =ᶠ[𝓝 s₀] endMat e A f i := by
    filter_upwards [(O i).isOpen.mem_nhds hs₀] with s hs
    simp [Function.comp_apply, (e.chart i).left_inv (e.mem hs)]
  exact (h_comp.congr_of_eventuallyEq h_id.symm).mdifferentiableWithinAt

private lemma endMat_comm (e : CurveFrames O J) (A : Remak.Bundle O V)
    (f : densitySubmodule e A →ₗ[ℂ] ℂ) (hker : ∀ d ∈ exactSubmodule e A, f d = 0) :
    ∀ i j s, s ∈ O i → s ∈ O j → ∀ v₀,
      endMat e A f j s (A.T i j s v₀) = A.T i j s (endMat e A f i s v₀) := by
  intro i j s₀ hi hj
  suffices hLij : endMat e A f i s₀ = (A.T j i s₀).comp ((endMat e A f j s₀).comp (A.T i j s₀)) by
    intro v₀
    rw [hLij]
    simp only [ContinuousLinearMap.comp_apply, A.cocycle j i j s₀ hj hi hj, A.refl j s₀ hj]
  apply traceEquiv.injective
  ext B
  have h_lhs : traceEquiv (endMat e A f i s₀) B = evalLambda e A f i s₀ hi B := by
    simp [endMat, hi]
  have h_rhs : traceEquiv ((A.T j i s₀).comp ((endMat e A f j s₀).comp (A.T i j s₀))) B =
      evalLambda e A f j s₀ hj (myTransport A i j s₀ B) := by
    have h_tr : LinearMap.trace ℂ V (((A.T j i s₀).comp ((endMat e A f j s₀).comp (A.T i j s₀))).comp B).toLinearMap =
        LinearMap.trace ℂ V ((endMat e A f j s₀).comp (myTransport A i j s₀ B)).toLinearMap := by
      let U := (A.T j i s₀).toLinearMap
      let T' := (A.T i j s₀).toLinearMap
      let M := (endMat e A f j s₀).toLinearMap
      let B' := B.toLinearMap
      change LinearMap.trace ℂ V ((U * (M * T')) * B') = LinearMap.trace ℂ V (M * (T' * (B' * U)))
      rw [mul_assoc U, LinearMap.trace_mul_comm ℂ U]
      simp only [mul_assoc]
    change _ = evalLambda e A f j s₀ hj (myTransport A i j s₀ B)
    rw [traceEquiv_apply, h_tr, ← traceEquiv_apply]
    simp [endMat, hj]
  rw [h_lhs, h_rhs]
  obtain ⟨φ_i, hφi, hcφi, htφi, hwi, φ_j, hφj, hcφj, htφj, hwj, hex⟩ :=
    pole_overlap_exact e A hi hj B
  rw [evalLambda_eq e A f hker i s₀ hi φ_i hφi hcφi htφi hwi B,
      evalLambda_eq e A f hker j s₀ hj φ_j hφj hcφj htφj hwj (myTransport A i j s₀ B)]
  have hz := hker (mkPole e A i φ_i hφi hcφi htφi (e.chart i s₀) hwi B -
      mkPole e A j φ_j hφj hcφj htφj (e.chart j s₀) hwj (myTransport A i j s₀ B)) hex
  rwa [map_sub, sub_eq_zero] at hz

private lemma sum_kernel_eq_zero (e : CurveFrames O J) (A : Remak.Bundle O V) (D : SepData e)
    [∀ k, CompactSpace ↥(sepK e D k)] [∀ k, CompactSpace ↥(D.M k)] [CompleteSpace V]
    (f : densitySubmodule e A →ₗ[ℂ] ℂ) (F : XSpace ι V (sepK e D) →L[ℂ] ℂ)
    (hker : ∀ d ∈ exactSubmodule e A, f d = 0)
    (hF_res : ∀ y₀ : densitySubmodule e A, F (resMap e A (sepK e D) (sepK_sub e D) y₀) = f y₀)
    (y : densitySubmodule e A) (c : ι → ℂ → ℂ)
    (hc_smooth : ∀ i, ContDiffOn ℝ ∞ (c i) (e.chart i).target)
    (hc_change : ∀ i j s, s ∈ O i → s ∈ O j → c i (e.chart i s) = J i j s 1 * c j (e.chart j s))
    (hc_dbar : ∀ i z, z ∈ (e.chart i).target →
      dbar (c i) z 1 = LinearMap.trace ℂ V ((endMat e A f i ((e.chart i).symm z)).comp (y.1 i z)).toLinearMap) :
    (∑ i, ∫ w in sepK e D i,
      F (sepKernel e A D i w (sepVal e D (resMap e A (sepK e D) (sepK_sub e D) y) i w))) = 0 := by
  have h_stokes := curveScalarStokes e D.ρ (fun i k => D.hρ k i) D.hρ_supp D.hρ_sum c hc_smooth hc_change
  rw [← h_stokes]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h_target_eq : (∫ w in (e.chart i).target, D.ρ i ((e.chart i).symm w) * dbar (c i) w 1) =
      ∫ w in sepK e D i, D.ρ i ((e.chart i).symm w) * dbar (c i) w 1 := by
    have hsub : sepK e D i ⊆ (e.chart i).target := sepK_sub e D i
    rw [← integral_indicator (e.chart i).open_target.measurableSet,
        ← integral_indicator (sepK_compact e D i).measurableSet]
    congr 1; funext w
    by_cases hwK : w ∈ sepK e D i
    · rw [Set.indicator_of_mem (hsub hwK), Set.indicator_of_mem hwK]
    · rw [Set.indicator_of_notMem hwK]
      by_cases hwt : w ∈ (e.chart i).target
      · rw [Set.indicator_of_mem hwt]
        have h0 : D.ρ i ((e.chart i).symm w) = 0 := by
          by_contra hn
          exact hwK ⟨(e.chart i).symm w, subset_closure hn, (e.chart i).right_inv hwt⟩
        rw [h0, zero_mul]
      · exact Set.indicator_of_notMem hwt _
  rw [h_target_eq]
  refine setIntegral_congr_fun (sepK_compact e D i).measurableSet fun w hw => ?_
  have hwt : w ∈ (e.chart i).target := sepK_sub e D i hw
  have hwc : e.chart i ((e.chart i).symm w) = w := (e.chart i).right_inv hwt
  have hsi : (e.chart i).symm w ∈ O i := by
    change _ ∈ (O i : Set S); rw [← e.source]; exact (e.chart i).map_target hwt
  have hcw : dbar (c i) w 1 = evalLambda e A f i ((e.chart i).symm w) hsi (y.1 i w) := by
    rw [hc_dbar i w hwt, ← traceEquiv_apply]
    change traceEquiv (endMat e A f i ((e.chart i).symm w)) (y.1 i w) = _
    simp [endMat, hsi]
  have h_ev' := evalLambda_eq e A f hker i ((e.chart i).symm w) hsi
    (D.χ i) (D.hχ i) (D.hcχ i) (D.htχ i) (by rw [hwc]; exact D.h1χ i w hw) (y.1 i w)
  have hrw : mkPole e A i (D.χ i) (D.hχ i) (D.hcχ i) (D.htχ i) (e.chart i ((e.chart i).symm w))
      (by rw [hwc]; exact D.h1χ i w hw) (y.1 i w) =
      mkPole e A i (D.χ i) (D.hχ i) (D.hcχ i) (D.htχ i) w (D.h1χ i w hw) (y.1 i w) := by
    apply Subtype.ext; dsimp only [mkPole]; congr 1; funext u; rw [hwc]
  have hpr := pole_push_res e A (sepK e D) (sepK_compact e D) (sepK_sub e D)
    (D.hM i) (D.hMs i) (D.hη_sm i).continuous (D.hη0 i)
    (D.χ i) (D.hχ i) (D.hcχ i) (D.htχ i) (D.hM_sub i)
    (fun u hu => mem_of_mem_nhds (D.hη1 i u hu)) (D.h1χ i w hw) (endWEquiv V (y.1 i w))
  have hpr'' : f (mkPole e A i (D.χ i) (D.hχ i) (D.hcχ i) (D.htχ i) w (D.h1χ i w hw) (y.1 i w)) =
      F (sepPhi e A D i (poleMap (D.χ i) (D.M i) w) (endWEquiv V (y.1 i w))) := by
    rw [← hF_res]
    exact (congrArg F hpr).symm
  have h_mul : D.ρ i ((e.chart i).symm w) *
      F (sepPhi e A D i (poleMap (D.χ i) (D.M i) w) (endWEquiv V (y.1 i w))) =
      F (sepKernel e A D i w (sepVal e D (resMap e A (sepK e D) (sepK_sub e D) y) i w)) := by
    have hv : sepVal e D (resMap e A (sepK e D) (sepK_sub e D) y) i w = endWEquiv V (y.1 i w) := by
      dsimp only [sepVal, resMap]; rw [dif_pos hw]; rfl
    rw [hv]
    change D.ρ i ((e.chart i).symm w) *
        F (sepPhi e A D i (poleMap (D.χ i) (D.M i) w) (endWEquiv V (y.1 i w))) =
      F (sepRho e D i w • sepPhi e A D i (poleMap (D.χ i) (D.M i) w) (endWEquiv V (y.1 i w)))
    rw [sepRho, if_pos hwt, map_smul, smul_eq_mul]
  rw [hrw] at h_ev'
  change F (sepKernel e A D i w (sepVal e D (resMap e A (sepK e D) (sepK_sub e D) y) i w)) =
    D.ρ i ((e.chart i).symm w) * dbar (c i) w 1
  rw [← h_mul, hcw, h_ev', hpr'']

private lemma serreSeparation_with_data (e : CurveFrames O J) (A : Remak.Bundle O V)
    (D : SepData e) [∀ k, CompactSpace ↥(sepK e D k)] [∀ k, CompactSpace ↥(D.M k)] :
    Remak.SerreSeparation e A := by
  letI : CompleteSpace V := FiniteDimensional.complete ℂ V
  letI : CompleteSpace EndV := FiniteDimensional.complete ℂ EndV
  intro zCocycle tests
  by_contra hnotExact
  obtain ⟨b, hb_smooth, hb_change⟩ := endCocyclePartition e A D.ρ (fun i k => D.hρ k i) D.hρ_supp D.hρ_sum zCocycle
  let a : ι → ℂ → EndV := fun i u => dbar (b i) u 1
  have ha_dens : Density e A a := density_of_partition e A zCocycle b hb_smooth hb_change
  let y : densitySubmodule e A := ⟨a, ha_dens⟩
  have hy_not : y ∉ exactSubmodule e A := fun hy =>
    hnotExact (exact_of_partition e A zCocycle b hb_smooth hb_change hy)
  let res := resMap e A (sepK e D) (sepK_sub e D)
  let R := smoothR e A D
  let T : XSpace ι V (sepK e D) →ₗ[ℂ] XSpace ι V (sepK e D) := res.comp R
  have hT_eq (x : XSpace ι V (sepK e D)) :
      T x = ∑ i, ∫ w in sepK e D i, sepKernel e A D i w (sepVal e D x i w) :=
    compactT_eq e A D x
  obtain ⟨f, F, _, hker, hF_eq, _, _, hint_ne⟩ :=
    separation_by_integral_kernels (sepK e D) (sepK_compact e D) (sepKernel e A D)
      (sepKernel_cont e A D) (sepVal e D) (sepVal_cont e D) (sepVal_norm e D) T hT_eq
      (exactSubmodule e A) R (fun x => sub_smoothR_res_mem e A D (R x)) y hy_not
  have hres_ne : (∑ i, ∫ w in sepK e D i, F (sepKernel e A D i w (sepVal e D (res y) i w))) ≠ 0 :=
    hint_ne (res y) (sub_smoothR_res_mem e A D y)
  have hF_res (y₀ : densitySubmodule e A) : F (res y₀) = f y₀ := by
    have hz : f (y₀ - R (res y₀)) = 0 := hker (sub_smoothR_res_mem e A D y₀)
    rw [map_sub, sub_eq_zero] at hz
    rw [hF_eq, ← hz]
  let L : Remak.Hom A A :=
    { matrix := endMat e A f
      hol := endMat_hol e A D f F (fun _ hd => hker hd) hF_eq
      comm := endMat_comm e A f (fun _ hd => hker hd) }
  obtain ⟨c, hc_smooth, hc_change, hc_dbar⟩ :=
    traceExact_of_partition e A zCocycle b hb_smooth hb_change L (tests L)
  exact hres_ne (sum_kernel_eq_zero e A D f F (fun _ hd => hker hd) hF_res y c hc_smooth hc_change hc_dbar)

/-- **Arbitrary-rank Serre separation** (`ComplexFiberBundle.Cohomology.SerreDuality.serreSeparation`):
Every holomorphic `End(A) ⊗ K_S`-valued 1-cocycle on a compact Riemann surface whose trace pairings
with all global holomorphic endomorphisms `L ∈ H^0(S, End A)` are scalar Čech-exact is Čech-exact. -/
theorem serreSeparation (e : CurveFrames O J) (hcov : ∀ s, ∃ i, s ∈ O i) (A : Remak.Bundle O V) :
    Remak.SerreSeparation e A := by
  obtain ⟨D⟩ := exists_sepData e hcov
  haveI (k : ι) : CompactSpace ↥(sepK e D k) := isCompact_iff_compactSpace.mp (sepK_compact e D k)
  haveI (k : ι) : CompactSpace ↥(D.M k) := isCompact_iff_compactSpace.mp (D.hM k)
  exact serreSeparation_with_data e A D

end MainSeparation

end ComplexFiberBundle.Cohomology.SerreDuality
