import ComplexFiberBundle.Geometry.HodgeVariation.BarGlue
import ComplexFiberBundle.Geometry.HodgeVariation.BarTest
import ComplexFiberBundle.Geometry.HodgeVariation.BarEstimate
import ComplexFiberBundle.Geometry.HodgeVariation.WeakBarL2

noncomputable section
open Complex MeasureTheory Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {U : Set ℂ} {u f g : ℂ → ℂ}

theorem WeakBar.allDiff (h : WeakBar univ u f) (hu : MemLp u 2 volume)
    (hf : MemLp f 2 volume) (hc : HasCompactSupport u) (hd : HasCompactSupport f)
    (l : List (Fin 2 × ℝ)) :
    WeakBar univ (barDiff l u) (barDiff l f) ∧
    MemLp (barDiff l u) 2 volume ∧ MemLp (barDiff l f) 2 volume ∧
    HasCompactSupport (barDiff l u) ∧ HasCompactSupport (barDiff l f) := by
  induction l with
  | nil => exact ⟨h,hu,hf,hc,hd⟩
  | cons p l ih =>
    obtain ⟨hw,h1,h2,h3,h4⟩ := ih
    exact ⟨hw.diff h1 h2 _ _,memLp_diffC h1 _ _,memLp_diffC h2 _ _,
      hasCompactSupport_diffC h3 _ _,hasCompactSupport_diffC h4 _ _⟩

theorem WeakBar.raise {k : ℕ} (h : WeakBar univ u f)
    (hu : MemLp u 2 volume) (hc : HasCompactSupport u) (hf : BarEstimate k f) :
    BarEstimate (k + 1) u := by
  obtain ⟨A,hA⟩ := hf.bounds
  let B := ‖basisOneI 0‖ + ‖basisOneI 1‖
  have hB (i : Fin 2) : ‖basisOneI i‖ ≤ B := by
    fin_cases i
    · exact le_add_of_nonneg_right (norm_nonneg _)
    · exact le_add_of_nonneg_left (norm_nonneg _)
  refine ⟨hc,lpNorm u 2 volume + 2 * |B| * |A|,?_⟩
  intro l hl
  cases l with
  | nil => exact ⟨hu,le_add_of_nonneg_right (by positivity)⟩
  | cons p l =>
    have hlen := Nat.le_of_succ_le_succ hl
    obtain ⟨hw,h1,h2,h3,h4⟩ := h.allDiff hu hf.memLp hc hf.compact l
    have hv : ‖basisOneI p.1‖ ≤ |B| := (hB p.1).trans (le_abs_self B)
    have ha := (hA l hlen).2.trans (le_abs_self A)
    refine ⟨memLp_diffC h1 _ _,(lpNorm_diffC_le h1 h2 h3 h4 hw _ _).trans ?_⟩
    apply le_add_of_nonneg_of_le lpNorm_nonneg
    exact mul_le_mul (mul_le_mul_of_nonneg_left hv (by norm_num)) ha lpNorm_nonneg (by positivity)

theorem BarTest.estimate (hf : BarTest U f) (k : ℕ) : BarEstimate k f := by
  induction k generalizing f with
  | zero => exact .start hf.compact (hf.smooth.continuous.memLp_of_hasCompactSupport hf.compact)
  | succ k ih =>
    exact (WeakBar.of_smooth hf.smooth).raise
      (hf.smooth.continuous.memLp_of_hasCompactSupport hf.compact) hf.compact (ih hf.bar)

variable {κ : Type} [Fintype κ]

theorem system_barEstimate (hU : IsOpen U) {w F G : κ → ℂ → ℂ} {P Q : κ → κ → ℂ → ℂ}
    (hw : ∀ i K, IsCompact K → K ⊆ U → MemLp (w i) 2 (volume.restrict K))
    (heq : ∀ i, WeakBar U (w i) (F i))
    (hform : ∀ i, F i =ᵐ[volume.restrict U] fun z =>
      G i z + ∑ j, (P i j z * w j z + Q i j z * conj (w j z)))
    (hG : ∀ i, ContDiffOn ℝ ∞ (G i) U)
    (hP : ∀ i j, ContDiffOn ℝ ∞ (P i j) U)
    (hQ : ∀ i j, ContDiffOn ℝ ∞ (Q i j) U)
    (k : ℕ) (i : κ) {φ : ℂ → ℂ} (hφ : BarTest U φ) : BarEstimate k (φ * w i) := by
  induction k generalizing i φ with
  | zero => exact .start hφ.compact.mul_right (hφ.mul_memLp (hw i))
  | succ k ih =>
    let A : κ → ℂ → ℂ := fun j => (φ * P i j) * w j
    let B : κ → ℂ → ℂ := fun j z => conj ((conj ((φ * Q i j) z)) * w j z)
    let D := dbar φ * w i + ((φ * G i) + ∑ j, (A j + B j))
    have hd : BarEstimate k D := by
      refine (ih i hφ.bar).add (((hφ.mul hU (hG i)).estimate k).add
        (BarEstimate.sum (F := fun j => A j + B j) ?_ Finset.univ))
      exact fun j => (ih j (hφ.mul hU (hP i j))).add
        (ih j (hφ.mul hU (hQ i j)).conjugate).conjugate
    have he : (dbar φ * w i + φ * F i) =ᵐ[volume] D := by
      filter_upwards [(ae_restrict_iff' hU.measurableSet).mp (hform i)] with z hz
      by_cases hy : z ∈ U
      · simp only [D,A,B,Pi.add_apply,Pi.mul_apply,Finset.sum_apply,hz hy,map_mul,
          starRingEnd_self_apply,mul_add,Finset.mul_sum,mul_assoc]
      · have hm : φ z = 0 := image_eq_zero_of_notMem_tsupport (fun hx => hy (hφ.sub hx))
        simp [D,A,B,Finset.sum_apply,hm]
    have hw' : WeakBar univ (φ * w i) D := by
      intro ψ hψ hc hs
      refine Eq.trans (integral_congr_ae ?_) ((heq i).cutoff hφ ψ hψ hc hs)
      filter_upwards [he] with z hz
      rw [hz]
    exact hw'.raise (hφ.mul_memLp (hw i)) hφ.compact.mul_right hd

theorem exists_barTest {x : ℂ} (hx : U ∈ 𝓝 x) :
    ∃ φ : ℂ → ℂ, BarTest U φ ∧ ∀ᶠ z in 𝓝 x, φ z = 1 := by
  obtain ⟨f,hf,hc,hs,_,he⟩ := exists_contDiff_tsupport_subset (n := ⊤) hx
  let φ := fun z => (Real.smoothTransition (2 * f z) : ℂ)
  have sub : tsupport φ ⊆ tsupport f := by
    apply closure_mono
    intro z hz
    by_contra ha
    have hz' : f z = 0 := not_ne_iff.mp ha
    exact hz (by simp [φ,hz'])
  refine ⟨φ,⟨ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp (contDiff_const.mul hs)),
    IsCompact.of_isClosed_subset hc (isClosed_tsupport _) sub,sub.trans hf⟩,?_⟩
  have ht : (1:ℝ)/2 < f x := by rw [he];norm_num
  filter_upwards [hs.continuous.continuousAt.eventually (lt_mem_nhds ht)] with z hz
  change 1/2 < f z at hz
  simp [φ,Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 * f z)]

/-- Interior regularity for a finite first-order system with smooth zeroth-order
coupling to both the unknowns and their complex conjugates. -/
theorem local_smooth_of_weakBar (hU : IsOpen U) {w F G : κ → ℂ → ℂ} {P Q : κ → κ → ℂ → ℂ}
    (hw : ∀ i K, IsCompact K → K ⊆ U → MemLp (w i) 2 (volume.restrict K))
    (heq : ∀ i, WeakBar U (w i) (F i))
    (hform : ∀ i, F i =ᵐ[volume.restrict U] fun z =>
      G i z + ∑ j, (P i j z * w j z + Q i j z * conj (w j z)))
    (hG : ∀ i, ContDiffOn ℝ ∞ (G i) U)
    (hP : ∀ i j, ContDiffOn ℝ ∞ (P i j) U)
    (hQ : ∀ i j, ContDiffOn ℝ ∞ (Q i j) U) :
    ∀ i, ∀ x ∈ U, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ∃ g : ℂ → ℂ, ContDiff ℝ ∞ g ∧ w i =ᵐ[volume.restrict V] g := by
  intro i x hx
  obtain ⟨φ,hφ,h1⟩ := exists_barTest (hU.mem_nhds hx)
  obtain ⟨V,hV,ho,hx'⟩ := _root_.eventually_nhds_iff.mp
    ((show ∀ᶠ z in 𝓝 x, z ∈ U from hU.mem_nhds hx).and h1)
  obtain ⟨g,hg,he⟩ := smooth_of_barEstimate
    (fun k => system_barEstimate hU hw heq hform hG hP hQ k i hφ)
  refine ⟨V,ho,hx',fun z hz => (hV z hz).1,g,hg,?_⟩
  filter_upwards [ae_restrict_mem ho.measurableSet,ae_restrict_of_ae he] with z hz he'
  simpa only [Pi.mul_apply,(hV z hz).2,one_mul] using he'

/-- The local representatives glue to a smooth representative on the whole open set. -/
theorem smooth_of_weakBar (hU : IsOpen U) {w F G : κ → ℂ → ℂ} {P Q : κ → κ → ℂ → ℂ}
    (hw : ∀ i K, IsCompact K → K ⊆ U → MemLp (w i) 2 (volume.restrict K))
    (heq : ∀ i, WeakBar U (w i) (F i))
    (hform : ∀ i, F i =ᵐ[volume.restrict U] fun z =>
      G i z + ∑ j, (P i j z * w j z + Q i j z * conj (w j z)))
    (hG : ∀ i, ContDiffOn ℝ ∞ (G i) U)
    (hP : ∀ i j, ContDiffOn ℝ ∞ (P i j) U)
    (hQ : ∀ i j, ContDiffOn ℝ ∞ (Q i j) U) :
    ∀ i, ∃ g : ℂ → ℂ, ContDiffOn ℝ ∞ g U ∧ w i =ᵐ[volume.restrict U] g := by
  intro i
  obtain ⟨g,hg,he⟩ := glue_smooth_representative
    (local_smooth_of_weakBar hU hw heq hform hG hP hQ i)
  exact ⟨g,hg,he.symm⟩

end ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
end
