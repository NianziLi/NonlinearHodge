import NonlinearBKNMorphism.Geometry.HarmonicMetrics.AlgebraicLineDuality
import NonlinearBKNMorphism.Geometry.FlatBundles.MatrixSubgroupProjections

noncomputable section

open ComplexFiberBundle.Geometry.FlatBundles.AffineCoordinates
open ComplexFiberBundle.Geometry.HarmonicMetrics.AlgebraicTangents
open Set

namespace NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {R : ReductiveGroup} {Γ : Type*} [Group Γ] (ρ : Γ →* R.Points)
    (red : R.ReductiveRep ρ)

/-- The matrix Zariski closure of the actual monodromy, in the original
affine coordinates for both the matrix and its inverse. -/
def algebraicImage : ReductiveGroup where
  n := R.n
  subgroup := (linearUnitCoordinates R.n).closureSubgroup (R.subgroup.subtype.comp ρ).range
  closed := by
    let D := Set.range (fun γ => (ρ γ).val)
    change zarClosure (zarClosure D) = zarClosure D
    apply Set.Subset.antisymm
    · intro x hx P hp
      exact hx P (fun y hy => hy P hp)
    · intro x hx P hp
      exact hp x hx
  reductive := red

/-- Closedness of the endpoint matrix group puts the closure in the
same group. -/
def algebraicInclusion : (algebraicImage ρ red).Points →* R.Points :=
  Subgroup.inclusion (show (algebraicImage ρ red).subgroup ≤ R.subgroup from by
    intro g hg
    change g ∈ (R.subgroup : Set (LinearUnits R.n))
    rw [← R.closed]
    intro P hp
    apply hg P
    rintro _ ⟨γ,rfl⟩
    exact hp _ (ρ γ).property)

theorem inAlgebraicImage (γ : Γ) : ∃ g, algebraicInclusion ρ red g = ρ γ :=
  ⟨⟨(ρ γ).val,fun _ hp => hp _ ⟨γ,rfl⟩⟩,rfl⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (T : R.Points →* Module.End ℂ V)

omit [FiniteDimensional ℂ V] in
theorem regularOnImage (ht : Regular T) :
    Regular (R := algebraicImage ρ red) (T.comp (algebraicInclusion ρ red)) := by
  intro l v
  obtain ⟨P,hP⟩ := ht l v
  exact ⟨P,fun g => hP (algebraicInclusion ρ red g)⟩

/-- Equations modulo an arbitrary subspace extend to the full matrix
closure by using all linear functionals of the quotient. -/
theorem equationOnImage (ht : Regular T) (N : Submodule ℂ V) (x y : V)
    (h : ∀ γ, T (ρ γ) x - y ∈ N) :
    ∀ g, T (algebraicInclusion ρ red g) x - y ∈ N := by
  intro g
  apply (Submodule.Quotient.mk_eq_zero N).mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  let q := l.comp N.mkQ
  obtain ⟨P,hP⟩ := ht q x
  let A := P - MvPolynomial.C (q y)
  have eval (a : R.Points) : MvPolynomial.eval (R.coord a) A = q (T a x - y) := by
    rw [show A = P - MvPolynomial.C (q y) from rfl,map_sub,MvPolynomial.eval_C,hP,map_sub]
  change q (T (algebraicInclusion ρ red g) x - y) = 0
  rw [← eval]
  apply g.property A
  rintro _ ⟨γ,rfl⟩
  change MvPolynomial.eval (R.coord (ρ γ)) A = 0
  rw [eval]
  change l (Submodule.Quotient.mk (T (ρ γ) x - y) : V ⧸ N) = 0
  rw [(Submodule.Quotient.mk_eq_zero N).mpr (h γ),map_zero]

end NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup
end
