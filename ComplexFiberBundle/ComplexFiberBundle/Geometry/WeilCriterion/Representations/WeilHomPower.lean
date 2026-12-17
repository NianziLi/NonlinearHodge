import ComplexFiberBundle.Geometry.WeilCriterion.Endomorphisms.WeilRemak

/-! # Powers of a bundle endomorphism and the local connection defect -/

noncomputable section

open TopologicalSpace
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.Weil.Remak

variable {S ι : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {O : ι → Opens S} {J : ι → ι → S → ℂ →L[ℂ] ℂ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {A : Bundle O V}

/-- Powers in the algebra of holomorphic bundle endomorphisms. -/
def Hom.power (N : Hom A A) (n : ℕ) : Hom A A where
  matrix i s := (N.matrix i s) ^ n
  hol i := by
    induction n with
    | zero =>
      simp only [pow_zero]
      exact mdifferentiableOn_const
    | succ n ih =>
      intro s hs
      simp only [pow_succ]
      exact (ih s hs).clm_comp (N.hol i s hs)
  comm i j s hi hj := by
    induction n with
    | zero =>
      intro x
      rw [pow_zero, pow_zero]
      rfl
    | succ n ih =>
      intro x
      rw [pow_succ, pow_succ]
      change (N.matrix j s ^ n) (N.matrix j s (A.T i j s x)) =
        A.T i j s ((N.matrix i s ^ n) (N.matrix i s x))
      rw [N.comm i j s hi hj, ih]

/-- If the two local connection splittings preserve the kernels of the
nth power, then so does their affine defect on an overlap. No regularity
of the family of kernels is used in this pointwise calculation. -/
theorem Hom.power_defect (N : Hom A A) (e : CurveFrames O J) (i j : ι)
    (s : S) (hi : s ∈ O i) (hj : s ∈ O j) (v : ℂ) (n : ℕ) (C E : V →L[ℂ] V)
    (hc : ∀ x, ((N.matrix i s)^n) x = 0 →
      ((N.matrix i s)^n) (C x) + e.D i ((N.power n).matrix i) s v x = 0)
    (he : ∀ x, ((N.matrix j s)^n) x = 0 →
      ((N.matrix j s)^n) (E x) + e.D j ((N.power n).matrix j) s (J i j s v) x = 0)
    (x : V) (hx : ((N.matrix j s)^n) (A.T i j s x) = 0) :
    ((N.matrix j s)^n) (e.D i (A.T i j) s v x + A.T i j s (C x) - E (A.T i j s x)) = 0 := by
  let F := N.power n
  have hxi : F.matrix i s x = 0 := by
    have h : F.matrix j s (A.T i j s x) = 0 := hx
    rw [F.comm i j s hi hj] at h
    have k := congrArg (A.T j i s) h
    rwa [A.cocycle i j i s hi hj hi, A.refl i s hi, map_zero] at k
  have d := F.differentiated e i j s hi hj v x
  rw [hxi, map_zero, add_zero] at d
  have ci : F.matrix i s (C x) = -e.D i (F.matrix i) s v x := eq_neg_of_add_eq_zero_left (hc x hxi)
  have ej : F.matrix j s (E (A.T i j s x)) =
      -e.D j (F.matrix j) s (J i j s v) (A.T i j s x) := eq_neg_of_add_eq_zero_left (he _ hx)
  change F.matrix j s _ = 0
  rw [map_sub, map_add, F.comm i j s hi hj, ci, ej, map_neg, ← d]
  abel

end NonlinearHodge.PaperGeometry.Weil.Remak
