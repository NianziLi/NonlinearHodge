import ComplexFiberBundle.Geometry.PeriodMaps.ReesLattice

/-! Period changes in the Rees frame, with no compatibility of the chosen splittings. -/
noncomputable section
open Set Filter Topology
open NzLean.VariationNonabelianHodgeStructure.PeriodCharts
namespace ComplexFiberBundle.Geometry.PeriodMaps.Rees
variable {k : ℕ}


/-- A change of flat integral marking and adapted frames. -/
structure Reframe (a b : HodgeFiber k) where
  T : H k ≃L[ℂ] H k
  U : D k ≃L[ℂ] D k
  B : D k ≃L[ℂ] D k
  j : ∀ u, b.j (U u) = T (a.j u)
  p : ∀ v, b.p (T v) = B (a.p v)
  integral : ∀ m, ∃ n, T (integerIn k m) = integerIn k n
  integral' : ∀ n, ∃ m, T (integerIn k m) = integerIn k n

namespace Reframe
variable {a b d : HodgeFiber k} (g : Reframe a b)

def symm : Reframe b a where
  T := g.T.symm
  U := g.U.symm
  B := g.B.symm
  j u := by
    apply g.T.injective
    rw [← g.j]
    simp
  p v := by
    apply g.B.injective
    rw [← g.p]
    simp
  integral m := by
    obtain ⟨n,h⟩ := g.integral' m
    exact ⟨n, by rw [← h, ContinuousLinearEquiv.symm_apply_apply]⟩
  integral' n := by
    obtain ⟨m,h⟩ := g.integral n
    exact ⟨m, by rw [← h, ContinuousLinearEquiv.symm_apply_apply]⟩

def change (t : ℂ) (z : Pair k) : Pair k :=
  (g.U z.1 + t • b.r (g.T (a.t z.2)), g.B z.2)

theorem change_zero (z : Pair k) : g.change 0 z = (g.U z.1, g.B z.2) := by
  simp [change]

theorem change_add (t : ℂ) (z w : Pair k) :
    g.change t (z + w) = g.change t z + g.change t w := by
  simp [change, smul_add, add_add_add_comm]

theorem change_encode (t : ℂ) (v : H k) :
    g.change t (encode a t v) = encode b t (g.T v) := by
  have h : b.r (g.T v) = g.U (a.r v) + b.r (g.T (a.t (a.p v))) := by
    have e := congrArg (fun x => b.r (g.T x)) (a.decompose v)
    simpa only [map_add, ← g.j, b.rj] using e
  simp only [change,encode_apply,h,map_smul,smul_add,g.p]

theorem decode_change {t : ℂ} (ht : t ≠ 0) (z : Pair k) :
    decode b t (g.change t z) = g.T (decode a t z) := by
  have e := g.change_encode t (decode a t z)
  rw [encode_decode a ht] at e
  rw [e, decode_encode b ht]

theorem change_inverse (t : ℂ) (z : Pair k) : g.symm.change t (g.change t z) = z := by
  by_cases ht : t = 0
  · subst t
    simp [change_zero, symm]
  · apply (punctured a ht).symm.injective
    change decode a t (g.symm.change t (g.change t z)) = decode a t z
    rw [g.symm.decode_change ht, g.decode_change ht]
    exact g.T.symm_apply_apply _

theorem change_period (t : ℂ) (z : Pair k) (n : ZVec k) :
    ∃ m : ZVec k, g.change t (z + translation a t n) =
      g.change t z + translation b t m := by
  obtain ⟨m,hm⟩ := g.integral n
  exact ⟨m, by rw [g.change_add,translation,translation,g.change_encode,hm]⟩

def map (t : ℂ) : Space a t → Space b t :=
  Quotient.lift (fun z => orbit b t (g.change t z)) (by
    rintro z _ ⟨n,rfl⟩
    exact (orbit_eq b t _ _).mpr (g.change_period t z n))

theorem map_apply (t : ℂ) (z : Pair k) :
    g.map t (orbit a t z) = orbit b t (g.change t z) := rfl

theorem map_inverse (t : ℂ) (x : Space a t) : g.symm.map t (g.map t x) = x := by
  induction x using Quotient.inductionOn with
  | _ z =>
    change g.symm.map t (g.map t (orbit a t z)) = orbit a t z
    rw [map_apply,map_apply,change_inverse]

def equiv (t : ℂ) : Space a t ≃ Space b t where
  toFun := g.map t
  invFun := g.symm.map t
  left_inv := g.map_inverse t
  right_inv := g.symm.map_inverse t

theorem change_hol (z : Pair k) (t : ℂ) : DifferentiableAt ℂ (fun u => g.change u z) t :=
  ((differentiableAt_const _).add (differentiableAt_id.smul_const _)).prodMk
    (differentiableAt_const _)

end Reframe

variable {S E I : Type*} [TopologicalSpace S] [TopologicalSpace (Point S k)]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {A : S → HodgeFiber k}

def marked (c : Frame E A) (s : S) (hs : s ∈ c.base.source) :
    Reframe (A s) (c.loc (c.base s)) where
  T := c.flat s
  U := c.ff s
  B := c.bb s
  j := c.jchange s hs
  p := c.pchange s hs
  integral := c.integral_map s hs
  integral' := c.integral_onto s hs

end ComplexFiberBundle.Geometry.PeriodMaps.Rees
end
