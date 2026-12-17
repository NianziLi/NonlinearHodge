import ComplexFiberBundle.Topology.Surfaces.SurfaceOppositePairs
import Mathlib.Analysis.Convex.Contractible

noncomputable section
open Set Metric Filter
open scoped Manifold Topology unitInterval
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000


/-- A logarithm on the plane comparing half-turns with lifts to the
universal cover of the punctured plane. -/
def halfTurn : ℂ := Real.pi * Complex.I

lemma halfTurn_exp : Complex.exp halfTurn = -1 := Complex.exp_pi_mul_I
lemma halfTurn_im : halfTurn.im = Real.pi := by simp [halfTurn]

lemma opposite_integer {a b : ℂ} (h : Complex.exp a = -Complex.exp b) :
    ∃ m : ℤ, a = b + (m:ℂ) * halfTurn := by
  have he : Complex.exp a = Complex.exp (b + halfTurn) := by rw [Complex.exp_add,halfTurn_exp,h,mul_neg_one]
  obtain ⟨m,hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  exact ⟨2*m+1,by rw [hm]; unfold halfTurn; push_cast; ring⟩

lemma halfTurn_displacement {f : ℂ → ℂ} (hc : Continuous f) (hn : ∀ z, f z ≠ 0)
    (he : ∀ z, f (z + halfTurn) = -f z) :
    ∃ (L : ℂ → ℂ) (n : ℤ), Continuous L ∧ (∀ z, Complex.exp (L z) = f z) ∧
      ∀ (m : ℤ) z, L (z + (m:ℂ) * halfTurn) = L z + (m:ℂ) * ((n:ℂ) * halfTurn) := by
  let F : C(ℂ,{z : ℂ // z ≠ 0}) := ⟨fun z => ⟨f z,hn z⟩,hc.subtype_mk _⟩
  obtain ⟨L,⟨_,hL⟩,_⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts F
    0 (Complex.log (f 0)) (Subtype.ext (Complex.exp_log (hn 0)))
  have hl (z) : Complex.exp (L z) = f z := congrArg Subtype.val (congrFun hL z)
  obtain ⟨n,h₀⟩ := opposite_integer (a:=L (0 + halfTurn)) (b:=L 0) (by rw [hl,he,hl])
  have h₁ (z) : L (z + halfTurn) = L z + (n:ℂ) * halfTurn := by
    have hd (x : ℂ) : Complex.exp (L (x + halfTurn) - L x) = -1 := by
      rw [Complex.exp_sub,hl,hl,he,neg_div,div_self (hn x)]
    have hh : L (z + halfTurn) - L z = L (0 + halfTurn) - L 0 :=
      Complex.isCoveringMap_exp.const_of_comp
        ((L.continuous.comp (continuous_id.add continuous_const)).sub L.continuous)
        (fun s t => Subtype.ext ((hd s).trans (hd t).symm)) z 0
    rw [h₀,add_sub_cancel_left] at hh
    rw [add_comm (L z)]
    exact sub_eq_iff_eq_add.mp hh
  refine ⟨L,n,L.continuous,hl,?_⟩
  intro m z
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih =>
    push_cast at ih ⊢
    rw [show z + ((m:ℂ) + 1) * halfTurn = z + (m:ℂ) * halfTurn + halfTurn by ring,
      h₁,ih]
    ring
  | pred m ih =>
    push_cast at ih ⊢
    have ht := h₁ (z + (-(m:ℂ) - 1) * halfTurn)
    rw [show z + (-(m:ℂ) - 1) * halfTurn + halfTurn = z + -(m:ℂ) * halfTurn by ring,
      ih] at ht
    rw [← sub_eq_of_eq_add ht]
    ring

/-- Extend an odd, nowhere zero map of a punctured closed disk to the
whole punctured plane by radial clipping. -/
def clipExp (R : ℝ) (z : ℂ) := (min 1 (R / ‖Complex.exp z‖)) • Complex.exp z

lemma clipExp_cont (R : ℝ) : Continuous (clipExp R) :=
  (continuous_const.min (continuous_const.div Complex.continuous_exp.norm
    (fun z => norm_ne_zero_iff.mpr (Complex.exp_ne_zero z)))).smul Complex.continuous_exp

lemma clipExp_mem {R : ℝ} (hr : 0 < R) (z : ℂ) : clipExp R z ∈ closedBall (0:ℂ) R := by
  have hp := norm_pos_iff.mpr (Complex.exp_ne_zero z)
  have ht : 0 < min 1 (R / ‖Complex.exp z‖) := lt_min one_pos (div_pos hr hp)
  rw [mem_closedBall_zero_iff,clipExp,norm_smul,Real.norm_of_nonneg ht.le]
  exact (le_div_iff₀ hp).mp (min_le_right _ _)

lemma clipExp_ne {R : ℝ} (hr : 0 < R) (z : ℂ) : clipExp R z ≠ 0 :=
  smul_ne_zero (lt_min one_pos (div_pos hr (norm_pos_iff.mpr (Complex.exp_ne_zero z)))).ne'
    (Complex.exp_ne_zero z)

lemma clipExp_shift (R : ℝ) (z : ℂ) : clipExp R (z + halfTurn) = -clipExp R z := by
  simp [clipExp,Complex.exp_add,halfTurn_exp]

lemma clipExp_eq {z : ℂ} {R : ℝ} (hz : ‖Complex.exp z‖ ≤ R) :
    clipExp R z = Complex.exp z := by
  have hp := norm_pos_iff.mpr (Complex.exp_ne_zero z)
  rw [clipExp,min_eq_left ((one_le_div hp).mpr hz),one_smul]

/-- Applying an odd punctured-disk map multiplies the angle change of a
path joining opposite vectors by an integer. -/
theorem Opposes.multiple {R : ℝ} (hr : 0 < R) {a : I → ℂ} (ha : Opposes a)
    (hb : ∀ t, ‖a t‖ ≤ R) {B : ℂ → ℂ} (hc : ContinuousOn B (closedBall 0 R))
    (hn : ∀ z ∈ closedBall (0:ℂ) R, z ≠ 0 → B z ≠ 0)
    (ho : ∀ z, B (-z) = -B z) :
    ∃ m n : ℤ, increment a = (m:ℝ) * Real.pi ∧
      increment (B ∘ a) = ((m*n:ℤ):ℝ) * Real.pi := by
  have hc' := hc.comp_continuous (clipExp_cont R) (clipExp_mem hr)
  obtain ⟨L,n,hL,hl,hd⟩ := halfTurn_displacement hc'
    (fun z => hn _ (clipExp_mem hr z) (clipExp_ne hr z))
    (fun z => by rw [Function.comp_apply,clipExp_shift,ho,Function.comp_apply])
  obtain ⟨g,hg,he⟩ := ha.exists_log
  obtain ⟨m,hm⟩ := opposite_integer (a:=g 1) (b:=g 0) (by rw [he,he,ha.ends])
  refine ⟨m,n,?_,?_⟩
  · rw [increment_eq hg he,hm]
    simp [halfTurn]
  · have hp (t) : Complex.exp (L (g t)) = (B ∘ a) t := by
      rw [hl,Function.comp_apply,clipExp_eq (R:=R) (z:=g t) (by rw [he]; exact hb t),
        he,Function.comp_apply]
    rw [increment_eq (hL.comp hg) hp,Function.comp_apply,Function.comp_apply,hm,hd]
    simp [halfTurn,mul_assoc]

lemma Opposes.unit {R : ℝ} (hr : 0 < R) {a : I → ℂ} (ha : Opposes a)
    (hb : ∀ t, ‖a t‖ ≤ R) {B : ℂ → ℂ} (hc : ContinuousOn B (closedBall 0 R))
    (hn : ∀ z ∈ closedBall (0:ℂ) R, z ≠ 0 → B z ≠ 0)
    (ho : ∀ z, B (-z) = -B z) (he : increment (B ∘ a) = Real.pi) :
    increment a = Real.pi ∨ increment a = -Real.pi := by
  obtain ⟨m,n,h₁,h₂⟩ := ha.multiple hr hb hc hn ho
  have ht : ((m*n:ℤ):ℝ) = 1 := mul_right_cancel₀ Real.pi_pos.ne'
    ((h₂.symm.trans he).trans (one_mul _).symm)
  have hp : m * n = 1 := by exact_mod_cast ht
  rcases Int.isUnit_iff.mp (show IsUnit m from ⟨⟨m,n,hp,(mul_comm n m).trans hp⟩,rfl⟩) with h|h
  · left; simp [h₁,h]
  · right; simp [h₁,h]

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
