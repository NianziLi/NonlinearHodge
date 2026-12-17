import ComplexFiberBundle.Geometry.PeriodMaps.PolarizedPeriodCharts
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Topology.Algebra.Group.Quotient

noncomputable section

open Set Filter
open scoped Topology

namespace NzLean.VariationNonabelianHodgeStructure.PeriodCharts

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {k : ℕ} (A : HodgeFiber k)

private theorem skew_pairing (v w : H k) : A.q v w = -A.q w v := by
  have h := A.alternating (v+w)
  simp only [map_add,add_apply,A.alternating,zero_add,add_zero] at h
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)

private def transposed : D k →L[ℂ] Cov k :=
  A.polar.toLinearMap.toContinuousLinearMap.flip

private lemma transposed_injective : Function.Injective (transposed A) := by
  intro u w h
  have he : A.q (A.j u) = A.q (A.j w) := by
    apply ContinuousLinearMap.ext
    intro v
    rw [skew_pairing A (A.j u),skew_pairing A (A.j w),
      ← A.polar_p, ← A.polar_p]
    exact congrArg (fun l : Cov k => -l (A.p v)) h
  exact (A.rj u).symm.trans ((congrArg A.r (A.q.injective he)).trans (A.rj w))

private def dualInverse (l : Cov k) : D k :=
  - A.r (A.q.symm (l.comp A.p))

private lemma dualInverse_right (l : Cov k) : transposed A (dualInverse A l) = l := by
  let z := A.q.symm (l.comp A.p)
  have hz (v : H k) : A.q z v = l (A.p v) := by
    unfold z
    rw [A.q.apply_symm_apply]
    rfl
  have hp : A.p z = 0 := by
    apply A.annihilator
    intro u
    rw [hz,A.pj,map_zero]
  have hj : A.j (A.r z) = z := by
    have h := A.decompose z
    rw [hp,map_zero,add_zero] at h
    exact h.symm
  apply ContinuousLinearMap.ext
  intro b
  change A.polar b (- A.r z) = l b
  rw [map_neg,show A.polar b (A.r z) = A.q (A.t b) (A.j (A.r z)) from rfl,
    hj,skew_pairing A,hz,A.pt,neg_neg]

/-- The transpose of the perfect quotient-filtration pairing. The convention
for the uncurried polarization here is q v w = Q(w,v). -/
def toCotangent : D k ≃L[ℂ] Cov k :=
  LinearEquiv.toContinuousLinearEquiv
    { (transposed A).toLinearMap with
      invFun := dualInverse A
      left_inv := fun u => transposed_injective A (dualInverse_right A (transposed A u))
      right_inv := dualInverse_right A }

theorem toCotangent_polar (u b : D k) :
    toCotangent A u b = A.polar b u := rfl

theorem toCotangent_p (u : D k) (v : H k) :
    toCotangent A u (A.p v) = A.q v (A.j u) := A.polar_p v u

theorem toCotangent_formula (u : D k) :
    toCotangent A u = -((A.q (A.j u)).comp A.t) := by
  apply ContinuousLinearMap.ext
  intro b
  exact skew_pairing A (A.t b) (A.j u)

theorem toCotangent_inverse (l : Cov k) :
    (toCotangent A).symm l = - A.r (A.q.symm (l.comp A.p)) := rfl

namespace Frame

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace (Point S k)]
  [NormedAddCommGroup E] [NormedSpace ℂ E] {A : S → HodgeFiber k} (c : Frame E A)

theorem cotangent_coord (s : S) (hs : s ∈ c.base.source) (u b : D k) :
    toCotangent (c.loc (c.base s)) (c.ff s u) (c.bb s b) = toCotangent (A s) u b :=
  c.polar_coord s hs b u

theorem cotangent_hol {x : E} (hx : x ∈ c.base.target) (u : D k) :
    DifferentiableAt ℂ (fun z : E × D k => toCotangent (c.loc z.1) z.2) (x,u) := by
  have hq : DifferentiableAt ℂ (fun y => (c.loc y).q.toContinuousLinearMap) x := by
    have h : DifferentiableAt ℂ (fun _ : E => (c.loc x).q.toContinuousLinearMap) x :=
      differentiableAt_const _
    apply h.congr_of_eventuallyEq
    filter_upwards [c.qflat x hx] with y hy
    rw [hy]
  have h1 : DifferentiableAt ℂ (fun z : E × D k => z.1) (x,u) := differentiableAt_fst
  have h2 : DifferentiableAt ℂ (fun z : E × D k => z.2) (x,u) := differentiableAt_snd
  have hj := ((c.jhol x hx).comp (x,u) h1).clm_apply h2
  have ht := (c.thol x hx).comp (x,u) h1
  have hqj := (hq.comp (x,u) h1).clm_apply hj
  simp only [toCotangent_formula]
  exact (hqj.clm_comp ht).neg

theorem cotangent_inverse_hol {x : E} (hx : x ∈ c.base.target) (l : Cov k) :
    DifferentiableAt ℂ (fun z : E × Cov k => (toCotangent (c.loc z.1)).symm z.2) (x,l) := by
  have hq : DifferentiableAt ℂ (fun y => (c.loc y).q.symm.toContinuousLinearMap) x := by
    have h : DifferentiableAt ℂ (fun _ : E => (c.loc x).q.symm.toContinuousLinearMap) x :=
      differentiableAt_const _
    apply h.congr_of_eventuallyEq
    filter_upwards [c.qflat x hx] with y hy
    rw [hy]
  have h1 : DifferentiableAt ℂ (fun z : E × Cov k => z.1) (x,l) := differentiableAt_fst
  have h2 : DifferentiableAt ℂ (fun z : E × Cov k => z.2) (x,l) := differentiableAt_snd
  have hp := h2.clm_comp ((c.phol x hx).comp (x,l) h1)
  have hr := (c.rhol x hx).comp (x,l) h1
  have hz := (hq.comp (x,l) h1).clm_apply hp
  exact (hr.clm_apply hz).neg

end Frame

/-- Integral periods in the quotient coordinates. -/
def periodHom : ZVec k →+ D k := A.p.toAddMonoidHom.comp (integerIn k)

theorem periodHom_injective : Function.Injective (periodHom A) := by
  intro m n h
  have he : integerReal k m = integerReal k n := A.realIso.injective h
  funext i
  have hi : (m i : ℝ) = (n i : ℝ) := congrFun he i
  exact Int.cast_injective hi

def periodBasis : Module.Basis (Fin (k+k)) ℝ (D k) :=
  (Pi.basisFun ℝ (Fin (k+k))).map A.realIso

theorem periodBasis_apply (i : Fin (k+k)) :
    periodBasis A i = periodHom A (intAxis k i) := by
  have he : Pi.basisFun ℝ (Fin (k+k)) i = integerReal k (intAxis k i) := by
    funext j
    simp [Pi.basisFun_apply,Pi.single_apply,integerReal,intAxis,eq_comm]
  rw [periodBasis,Module.Basis.map_apply,he]
  rfl

def periodLattice : Submodule ℤ (D k) :=
  Submodule.span ℤ (Set.range (periodBasis A))

def periodGroup : AddSubgroup (D k) := (periodLattice A).toAddSubgroup

theorem periodGroup_mem (b : D k) :
    b ∈ periodGroup A ↔ ∃ m : ZVec k, A.p (integerIn k m) = b := by
  change b ∈ Submodule.span ℤ (Set.range (periodBasis A)) ↔ b ∈ (periodHom A).range
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      exact ⟨intAxis k i,(periodBasis_apply A i).symm⟩
    | zero => exact (periodHom A).range.zero_mem
    | add x y _ _ hx hy => exact (periodHom A).range.add_mem hx hy
    | smul n x _ hx => exact (periodHom A).range.zsmul_mem hx n
  · rintro ⟨m,rfl⟩
    rw [← int_expand m,map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_zsmul,← periodBasis_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

theorem periodGroup_range : periodGroup A = (periodHom A).range :=
  SetLike.ext fun b => periodGroup_mem A b

instance periodLattice_discrete : DiscreteTopology ↥(periodLattice A) := by
  unfold periodLattice
  infer_instance

instance periodLattice_full : IsZLattice ℝ (periodLattice A) := by
  unfold periodLattice
  infer_instance

instance periodGroup_discrete : DiscreteTopology ↥(periodGroup A) :=
  periodLattice_discrete A

theorem periodGroup_span : Submodule.span ℝ (periodGroup A : Set (D k)) = ⊤ :=
  (periodLattice_full A).span_top

instance periodGroup_cocompact : CompactSpace (D k ⧸ periodGroup A) := by
  let π := QuotientAddGroup.mk' (periodGroup A)
  have hc : Continuous π := continuous_coinduced_rng
  have he : ∀ z w, w ∈ periodLattice A → π (z+w) = π z := by
    intro z w hw
    have hz : π w = 0 := (QuotientAddGroup.eq_zero_iff w).mpr hw
    rw [map_add,hz,add_zero]
  have h := IsZLattice.isCompact_range_of_periodic (periodLattice A) π hc he
  have hs : Function.Surjective π := QuotientAddGroup.mk'_surjective _
  rw [Set.range_eq_univ.mpr hs] at h
  exact ⟨h⟩

/-- The projected integral variation is a full lattice, in every rank. -/
theorem fullPeriodLattice :
    Function.Injective (fun m : ZVec k => A.p (integerIn k m)) ∧
    (∀ b, b ∈ periodGroup A ↔ ∃ m : ZVec k, A.p (integerIn k m) = b) ∧
    DiscreteTopology ↥(periodGroup A) ∧
    Submodule.span ℝ (periodGroup A : Set (D k)) = ⊤ ∧
    CompactSpace (D k ⧸ periodGroup A) :=
  ⟨periodHom_injective A, periodGroup_mem A, periodGroup_discrete A, periodGroup_span A,
    periodGroup_cocompact A⟩

end NzLean.VariationNonabelianHodgeStructure.PeriodCharts
end
