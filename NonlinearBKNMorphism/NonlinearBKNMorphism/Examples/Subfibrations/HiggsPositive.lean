import NonlinearBKNMorphism.Examples.Subfibrations.HiggsMetric

/-!
# The nilpotent arrow for an arbitrary positive metric

The obstruction to flatness is visible in the adjoint of the Higgs
field alone. No choice of diagonal metric or harmonic metric is needed.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.HiggsCurve.Bundle.Arrow

open Filter Matrix Complex
open scoped Matrix Topology ComplexConjugate ContDiff

variable {S ι : Type*} [TopologicalSpace S] {E : Bundle S ι} (u : E.Arrow)
    {H A P : Field ι}

/-- The first column of HP = θᴴH forces a nonzero lower entry even
when H is not diagonal. -/
theorem adjoint_lower {i : ι} {z : ℂ}
    (hu : u.φ i z ≠ 0) (hp : Positive (H i z))
    (ha : H i z * P i z = (u.θ i z)ᴴ * H i z) : P i z 1 0 ≠ 0 := by
  have h₀ : H i z 0 0 ≠ 0 := by
    have h : 0 < (H i z 0 0).re := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hp ![1,0] (by simp)
    exact fun he => by simp [he] at h
  intro hz
  have e₀ := congrFun (congrFun ha 0) 0
  have e₁ := congrFun (congrFun ha 1) 0
  simp only [θ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] at e₀ e₁
  have h' : P i z 0 0 = 0 := by
    have : H i z 0 0 * P i z 0 0 = 0 := by simpa [hz] using e₀
    exact (mul_eq_zero.mp this).resolve_left h₀
  have h₁ : conj (u.φ i z) ≠ 0 := by simpa using hu
  exact (mul_ne_zero h₁ h₀) (by simpa [hz,h',star_def] using e₁.symm)

/-- For any positive Hermitian metric and any (1,0)-connection matrix
the flatness test for the first summand fails. -/
theorem not_flat_of_positive (hu : u.Nonzero) (A : Field ι)
    (hp : ∀ i z, z ∈ (E.e i).target → Positive (H i z))
    (ha : ∀ i z, z ∈ (E.e i).target → H i z * P i z = (u.θ i z)ᴴ * H i z) :
    ¬ E.Invariant P E.first ∧ ¬ E.Flat u.θ A P E.first := by
  obtain ⟨i,x,hx,hφ⟩ := hu
  let z := E.e i x
  have hz : z ∈ (E.e i).target := (E.e i).map_source hx
  have hn : P i z 1 0 ≠ 0 := u.adjoint_lower hφ (hp i _ hz) (ha i _ hz)
  constructor
  · intro hin
    have hs := hin i x hx ![1,0] ⟨hx,rfl⟩
    exact hn (by simpa [z,Matrix.mulVec,dotProduct,Fin.sum_univ_two] using hs.2)
  · intro hflat
    have hlocal : ∀ᶠ w in 𝓝 z, ![1,0] ∈ E.first i ((E.e i).symm w) :=
      ((E.e i).open_target.eventually_mem hz).mono fun _ hw => ⟨(E.e i).map_target hw,rfl⟩
    have hs := (hflat i z hz (fun _ => ![1,0]) contDiffAt_const hlocal).2
    exact hn (by simpa [covariant,diff,Matrix.mulVec,dotProduct,Fin.sum_univ_two] using hs.2)

theorem harmonic_not_flat (hu : u.Nonzero) (hm : E.Metric H)
    (he : E.Equations u.θ H A P) :
    E.Invariant u.θ E.first ∧ ¬ E.Invariant P E.first ∧ ¬ E.Flat u.θ A P E.first :=
  ⟨u.first_invariant, u.not_flat_of_positive hu A hm.positive he.adjoint⟩

end NonlinearBKNMorphism.Examples.HiggsCurve.Bundle.Arrow
