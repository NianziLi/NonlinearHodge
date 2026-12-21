import NonlinearBKNMorphism.Geometry.HiggsBundles.CompatibleConnectionProjection
import Mathlib.Tactic.Abel

/-!
Li–Sheng, arXiv:2602.13838v3, §5, Definition 5.3, line 1845.
This proves the characterization of the connections inducing a fixed
principal partial form used in the independence of the Dolbeault operator.
The tangent models B, L and T represent the base, Lie algebra and total
space respectively. The induced structure is the one constructed in
CompatibleConnectionProjection.
-/

namespace NzLean.NonlinearHarmonicMetrics.PrincipalPartialFormDifference

noncomputable section

open scoped ContDiff Manifold
open NzLean.RelativelyKahlerFibrations.Lemma426
open NzLean.NonlinearHarmonicMetrics.CompatibleConnectionProjection (induced realization)

variable {B L T S H P : Type}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup L] [NormedSpace ℝ L]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [TopologicalSpace S] [ChartedSpace B S]
  [Group H] [TopologicalSpace H] [ChartedSpace L H]
  [TopologicalSpace P] [ChartedSpace T P]
  [NormedSpace ℂ L] [IsScalarTower ℝ ℂ L]
  [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]

variable (π : PrincipalAtlas ℝ B L T S H P)

/-- Equality of the partial forms on precisely the pairs whose projected
vectors are related by the complex structure of the base. -/
def SamePartial (A A' : PrincipalConnection π) : Prop :=
  ∀ (p : P) (u v : T),
    tangentD ℝ T B π.proj p v = Complex.I • tangentD ℝ T B π.proj p u →
    A.form p v - Complex.I • A.form p u =
      A'.form p v - Complex.I • A'.form p u

/-- A smooth adjoint-valued (1,0)-form in its horizontal equivariant
representation on P. The unique family c records its values on base
tangent vectors in each principal frame. Its transformation law is the
differential of inverse conjugation, and its last identity is the type
(1,0) condition on real tangent vectors. -/
def IsAdjointOneZero (a : P → T →L[ℝ] L) : Prop :=
  SmoothOne T L (fun p u => a p u) ∧
  (∀ (p : P) (ξ : L),
    a p (tangentD ℝ L T (fun g : H => π.act (p,g)) 1 ξ) = 0) ∧
  (∀ (g : H) (p : P) (u : T),
    a (π.act (p,g)) (tangentD ℝ T T (fun q : P => π.act (q,g)) p u) =
      tangentD ℝ L L (fun h : H => g⁻¹ * h * g) 1 (a p u)) ∧
  ∃! c : P → B →L[ℝ] L,
    (∀ (p : P) (u : T), a p u = c p (tangentD ℝ T B π.proj p u)) ∧
    (∀ (g : H) (p : P) (w : B),
      c (π.act (p,g)) w =
        tangentD ℝ L L (fun h : H => g⁻¹ * h * g) 1 (c p w)) ∧
    (∀ (p : P) (w : B), c p (Complex.I • w) = Complex.I • c p w)

/-- The difference descends by evaluating on horizontal lifts. The
splitting and reproduction identities prove factorization and uniqueness. -/
private theorem translationIff (A A' : PrincipalConnection π) :
    SamePartial π A A' ↔
      ∃! a : P → T →L[ℝ] L,
        IsAdjointOneZero π a ∧ A'.form = A.form + a := by
  constructor
  · intro h
    let a : P → T →L[ℝ] L := A'.form - A.form
    have ha_apply (p : P) (u : T) :
        a p u = A'.form p u - A.form p u := rfl
    have hadd : A'.form = A.form + a := by
      change A'.form = A.form + (A'.form - A.form)
      rw [add_comm, sub_add_cancel]
    have hver (p : P) (ξ : L) :
        a p (tangentD ℝ L T (fun g : H => π.act (p,g)) 1 ξ) = 0 := by
      rw [ha_apply, A'.reproduces, A.reproduces, sub_self]
    have hequiv (g : H) (p : P) (u : T) :
        a (π.act (p,g)) (tangentD ℝ T T (fun q : P => π.act (q,g)) p u) =
          tangentD ℝ L L (fun k : H => g⁻¹ * k * g) 1 (a p u) := by
      rw [ha_apply, ha_apply, A'.formEquivariant, A.formEquivariant, map_sub]
    let c : P → B →L[ℝ] L := fun p => (a p).comp (A.horizontal p)
    have hfactor (p : P) (u : T) :
        a p u = c p (tangentD ℝ T B π.proj p u) := by
      have hu := congrArg (a p) (A.decompose p u)
      rw [map_add, hver, add_zero] at hu
      exact hu.symm
    refine ⟨a, ⟨?_, hadd⟩, ?_⟩
    · refine ⟨?_, hver, hequiv, ?_⟩
      · intro x u
        exact (A'.smoothForm x u).sub (A.smoothForm x u)
      · refine ⟨c, ⟨hfactor, ?_, ?_⟩, ?_⟩
        · intro g p w
          have e := hequiv g p (A.horizontal p w)
          rw [A.invariant] at e
          exact e
        · intro p w
          have e := h p (A.horizontal p w) (A.horizontal p (Complex.I • w))
            (by simp only [A.splits])
          change a p (A.horizontal p (Complex.I • w)) =
            Complex.I • a p (A.horizontal p w)
          rw [ha_apply, ha_apply, smul_sub, sub_eq_iff_eq_add.mp e.symm]
          abel
        · intro d hd
          funext p
          apply ContinuousLinearMap.ext
          intro w
          have hw := hd.1 p (A.horizontal p w)
          rw [A.splits] at hw
          exact hw.symm
    · intro b hb
      exact add_left_cancel (hb.2.symm.trans hadd)
  · rintro ⟨a, ⟨ha, hsum⟩, _⟩ p u v hv
    obtain ⟨c, ⟨hf, _, hc⟩, _⟩ := ha.2.2.2
    have hae : a p v = Complex.I • a p u := by
      rw [hf p v, hf p u, hv, hc]
    rw [hsum]
    change A.form p v - Complex.I • A.form p u =
      (A.form p v + a p v) - Complex.I • (A.form p u + a p u)
    rw [hae, smul_add]
    abel

variable [IsManifold 𝓘(ℂ,B) ∞ S]
  [LieGroup 𝓘(ℂ,L) ∞ H]
  [IsManifold 𝓘(ℝ,T) ∞ P]

/-- For an admissible pair the vertical difference v − J_A u is the
fundamental vector of the partial form. The horizontal and fundamental
formula for J_A comes from the realization theorem. -/
private theorem verticalDefect (A : PrincipalConnection π)
    (p : P) (u v : T)
    (hv : tangentD ℝ T B π.proj p v = Complex.I • tangentD ℝ T B π.proj p u) :
    v - induced A p u =
      tangentD ℝ L T (fun g : H => π.act (p,g)) 1
        (A.form p v - Complex.I • A.form p u) := by
  let F : L →L[ℝ] T := tangentD ℝ L T (fun g : H => π.act (p,g)) 1
  have hj : induced A p u =
      A.horizontal p (tangentD ℝ T B π.proj p v) + F (Complex.I • A.form p u) := by
    rw [hv]
    have hsplit := ((realization π).1 A).1 p
      (tangentD ℝ T B π.proj p u) (A.form p u)
    exact (congrArg (induced A p) (A.decompose p u).symm).trans hsplit
  change v - induced A p u = F (A.form p v - Complex.I • A.form p u)
  rw [hj, map_sub]
  apply sub_eq_iff_eq_add.mpr
  calc
    v = A.horizontal p (tangentD ℝ T B π.proj p v) + F (A.form p v) :=
      (A.decompose p v).symm
    _ = _ := by abel

/-- Equality of the partial forms is equivalent both to equality of the
induced almost complex structures and to translation by a unique smooth
adjoint-valued form of type (1,0). -/
theorem characterization (A A' : PrincipalConnection π) :
    (SamePartial π A A' ↔ induced A = induced A') ∧
    (SamePartial π A A' ↔
      ∃! a : P → T →L[ℝ] L,
        IsAdjointOneZero π a ∧ A'.form = A.form + a) := by
  refine ⟨?_, translationIff π A A'⟩
  constructor
  · intro h
    funext p
    apply ContinuousLinearMap.ext
    intro u
    let v : T := A.horizontal p (Complex.I • tangentD ℝ T B π.proj p u)
    have hv : tangentD ℝ T B π.proj p v =
        Complex.I • tangentD ℝ T B π.proj p u := A.splits p _
    calc
      induced A p u = v - (v - induced A p u) := by abel
      _ = v - (v - induced A' p u) := by
        rw [verticalDefect π A p u v hv, verticalDefect π A' p u v hv,
          h p u v hv]
      _ = induced A' p u := by abel
  · intro h p u v hv
    calc
      A.form p v - Complex.I • A.form p u =
          A.form p (v - induced A p u) := by
        rw [verticalDefect π A p u v hv, A.reproduces]
      _ = A.form p (v - induced A' p u) := by rw [h]
      _ = A'.form p v - Complex.I • A'.form p u := by
        rw [verticalDefect π A' p u v hv, A.reproduces]

end

end NzLean.NonlinearHarmonicMetrics.PrincipalPartialFormDifference