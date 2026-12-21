import NonlinearBKNMorphism.Analysis.ChernLu.SymmetricCurvature

/-!
# Polar reduction to a single maximal flat

For a commuting family of axes, intersect the sphere and a curvature
level with the centralizers of successively more axes. The maximum
of a real inner product on each compact intersection centralizes the
next axis, by the infinitesimal action of its curvature operator.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal

open Schwarz Complex Set _root_.Metric Bochner
open scoped InnerProductSpace Topology Manifold

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {T : KahlerTensor V}

namespace SymmetricCurvature

variable (C : SymmetricCurvature T) {r : ℕ}

/-- A normalized system of strongly orthogonal disk axes. Its real span
is a maximal abelian subspace. All data are for this one flat. -/
structure CartanFrame (r : ℕ) where
  axis : Fin r → V
  orthogonal : ∀ i j, i ≠ j → ⟪axis i,axis j⟫_ℂ = 0
  unit : ∀ i, ‖axis i‖ = 1
  normalized : ∀ i, 2 * T.K (axis i) (axis i) = 1
  commute : ∀ i j, C.op (axis i) (axis j) = 0
  strong : ∀ i j, i ≠ j → C.op (I • axis i) (axis j) = 0
  maximal : ∀ x, (∀ i, C.op x (axis i) = 0) → ∃ t : Fin r → ℝ, x = ∑ i, t i • axis i

variable {C}

namespace CartanFrame

variable (A : C.CartanFrame r)

theorem mixed (i j : Fin r) (h : i ≠ j) (x y : V) :
    T.R (A.axis i) (A.axis j) x y = 0 := by
  have h₁ := C.tensor (A.axis i) (A.axis j) x y
  rw [A.commute,zero_apply,inner_zero_right] at h₁
  have h₂ := C.tensor (I • A.axis i) (A.axis j) x y
  rw [A.strong i j h,zero_apply,inner_zero_right,T.mul₁,T.mul₂,conj_I,
    ← sub_eq_zero.mp h₁.symm] at h₂
  have h₃ : (2 * I) * T.R (A.axis i) (A.axis j) x y = 0 := by
    linear_combination -h₂
  exact (mul_eq_zero.mp h₃).resolve_left (mul_ne_zero (by norm_num) I_ne_zero)

theorem diagonal (i j k l : Fin r) (h : i ≠ j ∨ i ≠ k ∨ i ≠ l) :
    T.R (A.axis i) (A.axis j) (A.axis k) (A.axis l) = 0 := by
  by_cases hij : i = j
  · subst j
    rcases h with h|h|h
    · exact (h rfl).elim
    · rw [T.symm₁]
      exact A.mixed _ _ h.symm _ _
    · rw [T.symm₂]
      exact A.mixed _ _ h _ _
  exact A.mixed _ _ hij _ _

theorem disks (x : V) (hx : ∀ i, C.op x (A.axis i) = 0) : DiskDirections T r x := by
  obtain ⟨t,ht⟩ := A.maximal x hx
  let f (i : Fin r) := (t i : ℂ) • A.axis i
  have hsum : x = ∑ i, f i := by simpa [f] using ht
  have he (i j k l : Fin r) :
      T.R (f i) (f j) (f k) (f l) =
        (t i : ℂ) * t j * t k * t l * T.R (A.axis i) (A.axis j) (A.axis k) (A.axis l) := by
    unfold f
    rw [T.mul₁,T.mul₂,T.symm₁,T.mul₁,T.symm₂,T.mul₂,T.symm₁,T.symm₂]
    simp only [conj_ofReal]
    ring
  refine ⟨f,hsum,?_,?_,?_⟩
  · intro i j h
    simp [f,A.orthogonal i j h]
  · intro i
    have hk := A.normalized i
    unfold KahlerTensor.K at hk
    rw [KahlerTensor.K,he]
    simp only [← Complex.ofReal_mul,Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,zero_mul,sub_zero]
    unfold f
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,A.unit,mul_one,← abs_pow,
      abs_of_nonneg (by positivity : 0 ≤ t i ^ 4)]
    linear_combination (t i ^ 4) * hk
  · intro i j k l h
    rw [he,A.diagonal i j k l h,mul_zero]

def level (v : V) (s : Finset (Fin r)) : Set V :=
  {x | ‖x‖ = ‖v‖ ∧ T.K x x = T.K v v ∧ ∀ i ∈ s, C.op x (A.axis i) = 0}

variable [FiniteDimensional ℂ V]

theorem compact_level (v : V) (s : Finset (Fin r)) : IsCompact (A.level v s) := by
  have hk : Continuous (fun x => T.K x x) := by
    have he : (fun x => T.K x x) = fun x => (⟪I • x,C.op (I • x) x x⟫_ℂ).re / 2 := by
      ext x
      rw [C.holomorphic]
      ring
    rw [he]
    fun_prop
  have hc : IsClosed (A.level v s) := by
    change IsClosed ({x : V | ‖x‖ = ‖v‖} ∩ ({x | T.K x x = T.K v v} ∩ {x | ∀ i ∈ s, C.op x (A.axis i) = 0}))
    refine (isClosed_eq continuous_norm continuous_const).inter
      ((isClosed_eq hk continuous_const).inter ?_)
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (by fun_prop) continuous_const
  exact (isCompact_sphere (0 : V) ‖v‖).of_isClosed_subset hc (fun x hx => by
    simpa only [mem_sphere,dist_zero_right] using hx.1)

theorem polar_level (v : V) (s : Finset (Fin r)) : (A.level v s).Nonempty := by
  induction s using Finset.induction_on with
  | empty => exact ⟨v,rfl,rfl,by simp⟩
  | @insert i s _ ih =>
    let a := A.axis i
    obtain ⟨x,hx,hm⟩ := (A.compact_level v s).exists_isMaxOn ih
      (f := fun y => (⟪a,y⟫_ℂ).re) (by fun_prop)
    have hor := C.carried_orbit x a x
    have hs (j : Fin r) (hj : j ∈ s) : C.op x a (A.axis j) = 0 := by
      rw [C.bianchi,hx.2.2 _ hj,A.commute]
      simp
    have ho (t : ℝ) : C.orbit x a x t ∈ A.level v s := by
      refine ⟨?_,?_,fun j hj => hor.central (hs j hj) ?_ t⟩
      · rw [hor.length,C.orbit_zero,hx.1]
      · rw [hor.curvature,C.orbit_zero,hx.2.1]
      · rw [C.orbit_zero,hx.2.2 _ hj]
    have hmax : IsLocalMax (fun t => (⟪a,C.orbit x a x t⟫_ℂ).re) 0 :=
      Filter.Eventually.of_forall fun t => by dsimp only; rw [C.orbit_zero]; exact hm (ho t)
    have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const (0 : ℝ) a).inner ℂ (hor 0))
    have he : C.op x a = 0 := C.flat x a (by
      simpa using hmax.hasDerivAt_eq_zero hd)
    refine ⟨x,hx.1,hx.2.1,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact he
    · exact hx.2.2 _ hj

include A in
theorem polar (v : V) : ∃ x, ‖x‖ = ‖v‖ ∧ T.K x x = T.K v v ∧ DiskDirections T r x := by
  obtain ⟨x,hn,hk,he⟩ := A.polar_level v Finset.univ
  exact ⟨x,hn,hk,A.disks x (fun i => he i (Finset.mem_univ i))⟩

include A in
theorem pinching (hr : 0 < r) (v : V) : 1 / (2 * r : ℝ) * ‖v‖ ^ 4 ≤ T.K v v := by
  obtain ⟨x,hn,hk,hx⟩ := A.polar v
  rw [← hn,← hk]
  exact disk_pinching T hr x hx

end CartanFrame
end SymmetricCurvature

end NonlinearBKNMorphism.ChernLu.Normal
