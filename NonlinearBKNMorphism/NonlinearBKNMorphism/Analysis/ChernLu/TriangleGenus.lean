import NonlinearBKNMorphism.Analysis.ChernLu.TriangleCohomology
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Fin

/-!
# Genus from the first cellular Betti number

The face rotation followed around paired edges permutes all oriented
corners. Its cycles are the vertex links. Computing its sign from
faces and edges and then from the vertex links proves that the
first Betti number of the triangulated orientable surface is even.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal.HalfPlane

open Set Bochner Module Equiv Equiv.Perm Real
open scoped Manifold ContDiff Classical

theorem Triangle.angle_lt_pi (T : Triangle) (j : Fin 3) : T.angle j < π := by
  have ha : T.a ∈ Icc T.a T.b := left_mem_Icc.mpr T.ab.le
  have hb : T.b ∈ Icc T.a T.b := right_mem_Icc.mpr T.ab.le
  fin_cases j
  · change π / 2 + T.lower.turn T.a < π
    linarith [(T.lower.turn_range (T.lo _ ha)).2]
  · change π / 2 - T.upper.turn T.a < π
    linarith [(T.upper.turn_range (T.hi _ ha)).1]
  · change T.upper.turn T.b - T.lower.turn T.b < π
    linarith [(T.upper.turn_range (T.hi _ hb)).2,(T.lower.turn_range (T.lo _ hb)).1]

namespace Triangulation

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℝ,B) ∞ S]
    {g : MetricTensor B S} {F V E : Type*} (A : Triangulation g F V E)

/-- Starting with a directed edge, cross it and take the next edge in
the newly reached oriented face. -/
def rotate : Perm (F × Fin 3) :=
  prodCongrRight (fun _ : F => finRotate 3) *
    A.sides.symm.permCongr (prodCongrRight (fun _ : E => swap false true))

/-- Each vertex link consists of a single circuit. -/
def Links : Prop :=
  ∀ i j, A.vertex i = A.vertex j ↔ A.rotate.SameCycle i j

theorem vertex_surj : Function.Surjective A.vertex := by
  intro v
  have hz : (0 : ℝ) ∈ Ico (0 : ℝ) (2 * π) := ⟨le_rfl,by positivity⟩
  rw [← A.full v] at hz
  obtain ⟨j,-⟩ := mem_iUnion.mp hz
  exact ⟨j.val,j.property⟩

variable {A}

theorem Links.no_fixed (h : A.Links) (i : F × Fin 3) : A.rotate i ≠ i := by
  intro he
  have hu (x : ℝ) (hx : x ∈ Ico (0 : ℝ) (2 * π)) : x ∈ sector A.face A.start i := by
    rw [← A.full (A.vertex i)] at hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    have hij := ((h i j.val).mp j.property.symm).eq_of_left he
    rwa [hij]
  have h₀ := (hu 0 ⟨le_rfl,by positivity⟩).1
  have hπ := (hu π ⟨pi_pos.le,by linarith [pi_pos]⟩).2
  linarith [(A.face i.1).T.angle_lt_pi i.2]

variable [Fintype F] [Fintype V] [Fintype E]

omit [Fintype E] in
theorem Links.card (h : A.Links) :
    A.rotate.cycleFactorsFinset.card = Fintype.card V := by
  let i := Function.surjInv A.vertex_surj
  have hi : Function.RightInverse i A.vertex := Function.surjInv_eq A.vertex_surj
  have hs (k : F × Fin 3) : k ∈ A.rotate.support := mem_support.mpr (h.no_fixed k)
  let c : V → A.rotate.cycleFactorsFinset :=
    fun v => ⟨A.rotate.cycleOf (i v),cycleOf_mem_cycleFactorsFinset_iff.mpr (hs _)⟩
  have hc : Function.Bijective c := by
    constructor
    · intro v w he
      have hvw : A.rotate.cycleOf (i v) = A.rotate.cycleOf (i w) := congrArg Subtype.val he
      have hl := (h (i v) (i w)).mpr
        ((sameCycle_iff_cycleOf_eq_of_mem_support (hs _) (hs _)).mpr hvw)
      exact (hi v).symm.trans (hl.trans (hi w))
    · rintro ⟨d,hd⟩
      obtain ⟨k,hk⟩ := (mem_cycleFactorsFinset_iff.mp hd).1.nonempty_support
      refine ⟨A.vertex k,Subtype.ext ?_⟩
      exact ((h _ _).mp (hi (A.vertex k))).cycleOf_eq.trans
        ((eq_cycleOf_of_mem_cycleFactorsFinset_iff _ _ hd k).mpr hk).symm
  simpa using (Fintype.card_congr (Equiv.ofBijective c hc)).symm

omit [Fintype V] in
theorem sign_rotate (A : Triangulation g F V E) :
    Perm.sign A.rotate = (-1 : ℤˣ) ^ Fintype.card E := by
  rw [rotate,Perm.sign_mul,sign_permCongr,sign_prodCongrRight,sign_prodCongrRight]
  simp [sign_swap (by decide : false ≠ true),sign_finRotate]

theorem Links.parity (h : A.Links) :
    (Fintype.card F * 3 + Fintype.card V) % 2 = Fintype.card E % 2 := by
  have hu : A.rotate.support = Finset.univ :=
    Finset.eq_univ_of_forall fun i => mem_support.mpr (h.no_fixed i)
  have hs := A.sign_rotate
  rw [sign_of_cycleType,sum_cycleType,hu,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
    cycleType_def,Multiset.card_map,← Finset.card_def,h.card] at hs
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  have he : Even (Fintype.card F * 3 + Fintype.card V) ↔ Even (Fintype.card E) := by
    rw [← neg_one_pow_eq_one_iff_even hne,← neg_one_pow_eq_one_iff_even hne,hs]
  rw [Nat.even_iff,Nat.even_iff] at he
  omega

namespace Oriented

/-- The genus, defined as half the first cellular Betti number. -/
def genus (o : A.Oriented) : ℕ := finrank ℝ o.HOne / 2

theorem finrank_eq [Nonempty F] (o : A.Oriented) (h : A.Links) :
    finrank ℝ o.HOne = 2 * o.genus := by
  have hp := h.parity
  have he := o.euler_eq
  unfold euler at he
  unfold genus
  omega

theorem euler_genus [Nonempty F] (o : A.Oriented) (h : A.Links) :
    euler F V E = 2 - 2 * (o.genus : ℤ) := by
  rw [o.euler_eq,o.finrank_eq h]
  push_cast
  rfl

end Oriented
end Triangulation
end NonlinearBKNMorphism.ChernLu.Normal.HalfPlane
