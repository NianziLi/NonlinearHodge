import NonlinearBKNMorphism.Geometry.HarmonicMetrics.CountablePolynomialImage
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.ExpInvariantRange

noncomputable section
open Module NormedSpace
open NzLean.NonlinearHarmonicMetrics.Definition520
open ComplexFiberBundle.Geometry.FlatBundles.AffineCoordinates

namespace ComplexFiberBundle.Geometry.HarmonicMetrics.MatrixAtlas

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [FiniteDimensional ℂ A]

theorem finite_range_of_regular_exp_invariant (R : ReductiveGroup)
    (i : R.Points →* A) (hi : Function.Injective i) (hc : HolomorphicallyClosed i)
    (f : R.Points → ℂ) (hp : IsPoly R.coord f)
    (hf : ∀ (g k : R.Points) (x : matrixTangent i), i k = exp x.val → f (g * k) = f g) :
    (Set.range f).Finite := by
  have h := countable_range_of_exp_invariant i hi hc f hf
  obtain ⟨P,hP⟩ := hp
  have e : (fun g => MvPolynomial.eval (R.coord g) P) = f := funext hP
  rw [← e] at h ⊢
  exact finite_range_of_countable R P h

/-- A regular representation trivial on all tangent exponentials has
finite image. The embedding defining the tangent space can be a graph. -/
theorem finite_rep_of_regular_exp_invariant {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (R : ReductiveGroup)
    (i : R.Points →* A) (hi : Function.Injective i) (hc : HolomorphicallyClosed i)
    (T : R.Points →* Module.End ℂ V)
    (ht : ∀ (l : Module.Dual ℂ V) (v : V), ∃ P : MvPolynomial (Slot R.n) ℂ,
      ∀ g : R.Points, MvPolynomial.eval (R.coord g) P = l (T g v))
    (hf : ∀ (k : R.Points) (x : matrixTangent i), i k = exp x.val → T k = 1) :
    (Set.range T).Finite := by
  let b := finBasis ℂ V
  let I := Fin (finrank ℂ V) × Fin (finrank ℂ V)
  let w (j : I) (U : Module.End ℂ V) := b.coord j.1 (U (b j.2))
  let S (j : I) := Set.range (fun g => w j (T g))
  have hs (j : I) : (S j).Finite := by
    apply finite_range_of_regular_exp_invariant R i hi hc _ (ht (b.coord j.1) (b j.2))
    intro g k x hx
    rw [map_mul, hf k x hx, mul_one]
  have : ∀ j, Finite (S j) := fun j => (hs j).to_subtype
  let E : Set.range T → ∀ j, S j := fun u j =>
    ⟨w j u.val, by obtain ⟨g,hg⟩ := u.property; exact ⟨g,congrArg (w j) hg⟩⟩
  rw [← Set.finite_coe_iff]
  refine Finite.of_injective E ?_
  intro u v h
  apply Subtype.ext
  apply b.ext
  intro k
  apply b.ext_elem
  intro l
  exact congrArg Subtype.val (congrFun h (l,k))

end ComplexFiberBundle.Geometry.HarmonicMetrics.MatrixAtlas
