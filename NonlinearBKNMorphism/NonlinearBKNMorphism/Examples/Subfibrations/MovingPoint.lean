import NonlinearBKNMorphism.Cohomology.Transgression.Prime

/-!
# Check on a moving point in a Hermitian vector space

When the relative dimension is zero the fiber integral is a finite sum.
Use one point moving with constant velocity, and a linear Hamiltonian.
The final calculation uses nonzero energy difference and nonzero variation.
-/

noncomputable section
open MeasureTheory Filter Topology

namespace NonlinearBKNMorphism.Transgression

namespace MovingPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def jet (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] : NormalJet E 0 where
  moving := fun i => Fin.elim0 i
  velocity := fun i => Fin.elim0 i
  tangent := fun i => Fin.elim0 i
  dVelocity := fun i => Fin.elim0 i
  second := fun i => Fin.elim0 i
  initial := fun i => Fin.elim0 i
  same := fun i => Fin.elim0 i
  time := fun i => Fin.elim0 i
  space := fun i => Fin.elim0 i
  spatial := fun i => Fin.elim0 i
  symmetric := fun i => Fin.elim0 i
  normal := fun i => Fin.elim0 i

private theorem volume (t : ℝ) : (jet E).volume t = 1 := by
  simp [NormalJet.volume]

def hamiltonian (v : E) : (ℝ × E) →L[ℝ] ℝ :=
  -(Complex.imCLM.comp (((innerSL ℂ v).restrictScalars ℝ).comp (ContinuousLinearMap.snd ℝ ℝ E)))

def motion (a v : E) :
    NormalVariation 0 (fun _ : Unit => a) (fun _ => v) (fun _ => 0) where
  jet := fun _ => jet E
  regular := fun _ => by rw [volume]; exact one_ne_zero
  path := fun _ t => t • a
  speed := fun _ => by simpa using! (hasDerivAt_id' (0 : ℝ)).smul_const a
  agree := fun _ i => Fin.elim0 i
  tangent := fun _ => 0
  orthogonal := fun _ => by simp [symp]
  potential := fun _ => hamiltonian v
  differential := fun _ => hamiltonian v
  differentiable := fun _ => (hamiltonian v).hasFDerivAt
  horizontal := fun _ => by simp [hamiltonian]
  hamiltonian := fun _ w => by simp [hamiltonian, symp]

private theorem integrand_eq (a v : E) (t : ℝ) (x : Unit) :
    (motion a v).integrand t x = t * symp a v := by
  rw [symp_skew a v]
  simp [NormalVariation.integrand, motion, NormalJet.density, volume, hamiltonian,
    symp]

abbrev ν := Measure.dirac ()

private theorem controlled (a v : E) : Controlled ν (motion a v).integrand := by
  simp_rw [show (motion a v).integrand = fun t _ => t * symp a v from
    funext fun t => funext fun x => integrand_eq a v t x]
  refine ⟨Eventually.of_forall fun _ => aestronglyMeasurable_const, integrable_const _,
    Set.univ, Filter.univ_mem, fun _ => symp a v, integrable_const _, ?_⟩
  refine Eventually.of_forall fun _ => LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_
  simp [Real.dist_eq, ← sub_mul, abs_mul, mul_comm]

theorem variation (a v : E) :
    HasDerivAt ((motion a v).beta ν) (symp a v) 0 := by
  simpa [ν] using (motion a v).first_variation (controlled a v)
    (integrable_const _) (integrable_const _)

def c (_ : Unit) : Components ℂ := ⟨1, 0, -1, 1⟩

/-- Nontrivial contraction in the second real direction. -/
theorem explicit_variation :
    deriv ((motion (imagA (c ())) (realK (c ()))).beta ν) 0 = -2 := by
  rw [(variation _ _).deriv]
  norm_num [symp, c, imagA, realK, RCLike.inner_apply]

theorem explicit_dc :
    (∫ x, (c x).conjugateEnergy ∂ν) - (∫ x, (c x).energy ∂ν) = -4 := by
  have h := transgression_dc_direction c
    (motion (realA (c ())) (imagK (c ()))) (motion (imagA (c ())) (realK (c ())))
    (controlled _ _) (controlled _ _) (integrable_const _) (integrable_const _)
    (integrable_const _) (integrable_const _) (integrable_const (0 : ℝ))
    (integrable_const ((c ()).conjugateEnergy)) (integrable_const ((c ()).energy))
  rw [h, explicit_variation, (variation _ _).deriv]
  norm_num [symp, c, realA, imagK]

/-- The same datum also tests the first transgressed identity, with
unit volume and a nonzero Higgs operator. -/
def direction : PrimeDirection ν c where
  F := fun _ => ⊥
  v := fun _ => -1
  w := fun _ => 0
  H := fun _ => 0
  R := fun _ => 0
  B := fun _ => 0
  ζ := 0
  theta := fun _ => by
    simp [c]
    exact (Submodule.starProjection_eq_self_iff.mpr Submodule.mem_top).symm
  conjugate := fun _ => by
    simp [c]
    exact (Submodule.starProjection_eq_self_iff.mpr Submodule.mem_top).symm
  coupling := fun _ => by simp
  equivariance := fun _ => by simp [symp]
  φ := fun _ => MeasurableEquiv.refl Unit
  g := fun _ => 0
  pres := Eventually.of_forall fun _ => MeasurePreserving.id _
  ctrl := by
    refine ⟨Eventually.of_forall fun _ => aestronglyMeasurable_const, integrable_const _,
      Set.univ, Filter.univ_mem, fun _ => 0, integrable_const _, ?_⟩
    refine Eventually.of_forall fun _ => LipschitzOnWith.of_dist_le_mul fun _ _ _ _ => ?_
    simp
  flow := fun _ => by
    simpa [symp] using! hasDerivAt_const (0 : ℝ) (0 : ℝ)
  hT := by simp [symp]
  hP := integrable_const (c ()).prime
  hQ := integrable_const (c ()).doublePrime
  hH := integrable_const (symp (realA (c ())) (imagA (c ())) + 0)
  hζ := integrable_const _
  hRB := integrable_const _

theorem explicit_prime :
    (∫ x, Frame.prime (fun s (_ : Fin 1) => c s) x ∂ν) -
      (∫ x, Frame.doublePrime (fun s (_ : Fin 1) => c s) x ∂ν) = 1 := by
  rw [transgression_prime_harmonic (c := fun s (_ : Fin 1) => c s)
    (fun _ => direction) (fun _ _ => zero_add _)]
  simp [formTrace, transgressedCoefficient, ν, direction, normal_wirtinger, c]

end MovingPoint
end NonlinearBKNMorphism.Transgression
