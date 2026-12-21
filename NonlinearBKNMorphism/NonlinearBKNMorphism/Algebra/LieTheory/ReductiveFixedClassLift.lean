import NonlinearBKNMorphism.Algebra.LieTheory.AdjointDifferential

/-!
# Fixed representatives for the adjoint in exponential coordinates

Li–Sheng, arXiv:2602.13838v3, lines 314 and 1052, Theorem 5.16.
This is the fixed class step in the bounded displacement argument.

We use the intrinsic coordinate algebra of a complex reductive Lie
group, the holomorphic representative functions. Their right translates
span finite-dimensional spaces. The Zariski closure is taken in G itself.
The reductivity hypothesis concerns this Lie subgroup, in the compact
complexification and finite component formulation of line 1052.

We verify directly that the adjoint coefficients are representative
functions. The compact and finite averages in `fixedClass` then give
the required equivariant retraction. We also give the comparison with
closed algebraic coordinates and a separate proof for the Zariski
topology induced by a matrix presentation.
-/

noncomputable section

open NzLean.NonlinearHarmonicMetrics.Definition520
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow

open Filter
open scoped Topology
open NonlinearHodge.PaperGeometry
open NzLean.ComplexGeometry.HolomorphicTau
open private ExpChart.Ad_one ExpChart.Ad_mul ExpChart.diffAd from NonlinearBKNMorphism.Algebra.LieTheory.CartanAdjointWeightFlow
open private linearRetract from NonlinearBKNMorphism.Geometry.AssociatedBundles.FiniteSplittingOfReductiveAction

namespace ComplexFiberBundle.Algebra.LieGroups.FixedClassLift

universe u

variable {G Γ : Type*} [Group G] [TopologicalSpace G] [Group Γ]
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] (c : ExpChart G E)

/-- Complex differentiability in the exponential chart translated to g. -/
def ChartDiffAt (f : G → ℂ) (g : G) : Prop :=
  DifferentiableAt ℂ (fun x : E => f (g * c.exp x)) 0

/-- The intrinsic holomorphic representative functions on a complex Lie
 group. The finite-dimensional condition is on the right translation
 orbit of the scalar function itself. -/
def HolomorphicRepresentative (f : G → ℂ) : Prop :=
  (∀ g : G, ChartDiffAt c f g) ∧
    ∃ W : Submodule ℂ (G → ℂ), FiniteDimensional ℂ W ∧
      ∀ h : G, (fun g => f (g * h)) ∈ W

/-- Common zeros of the regular functions vanishing on S, in the
 intrinsic representative-function description of the affine structure. -/
def groupZariskiClosure (S : Set G) : Set G :=
  {g | ∀ f : G → ℂ, HolomorphicRepresentative c f →
    (∀ a ∈ S, f a = 0) → f g = 0}

/-- Reductivity of a complex Lie subgroup of G. The inclusion identifies
 its carrier with S with the induced topology. Holomorphicity of the
 inclusion is expressed by pullback of germs of scalar holomorphic
 functions. The last conjunct is the compact-complexification definition
 from Li–Sheng, line 1052. -/
def ReductiveLieSubgroup (S : Set G) : Prop :=
  ∃ (H : ComplexManifold.{u}) (_ : Group H.carrier) (j : H.carrier →* G),
    Topology.IsEmbedding (fun h => j h) ∧ Set.range j = S ∧
    (∀ (h : H.carrier) (f : G → ℂ),
      (∀ᶠ a in 𝓝 (j h), ChartDiffAt c f a) →
      ScalarAt H h (fun k => f (j k))) ∧ Reductive H

section CoordinateComparison

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] (d : ExpChart G V) {n : ℕ}

/-- Comparison for a closed algebraic embedding, whose coordinate-ring
 map pulls the matrix polynomials back onto the regular functions of G.
 The same Lie subgroup realizes the matrix closure. In particular the
 compact complexification and the finite coset representatives transfer
 without choosing either of them again. -/
theorem monodromyInClosedCoordinates (ι : G →* LinearUnits n)
    (hinj : Function.Injective ι)
    (closed : zarClosure (Set.range ι) = Set.range ι)
    (coord : ∀ f : G → ℂ, HolomorphicRepresentative d f ↔
      ∃ P : MvPolynomial (Slot n) ℂ, ∀ a, MvPolynomial.eval (entries (ι a)) P = f a)
    (ρ : Γ →* G)
    (red : ReductiveLieSubgroup d (groupZariskiClosure d (Set.range ρ))) :
    ReductiveMonodromy (ι.comp ρ) := by
  obtain ⟨H,grp,j,hj,cl,hres,hH⟩ := red
  have inj : Function.Injective j := hj.injective
  refine ⟨H,grp,ι.comp j,hinj.comp inj,?_,?_,hH⟩
  · ext y
    constructor
    · rintro ⟨h,rfl⟩
      have mem : j h ∈ groupZariskiClosure d (Set.range ρ) := by
        rw [← cl]
        exact Set.mem_range_self h
      intro P hp
      let f : G → ℂ := fun a => MvPolynomial.eval (entries (ι a)) P
      have hf : HolomorphicRepresentative d f :=
        (coord f).mpr ⟨P,fun _ => rfl⟩
      apply mem f hf
      rintro _ ⟨γ,rfl⟩
      exact hp ((ι.comp ρ) γ) (Set.mem_range_self γ)
    · intro hy
      have hi : y ∈ Set.range ι := by
        rw [← closed]
        intro P hp
        apply hy
        rintro _ ⟨γ,rfl⟩
        exact hp (ι (ρ γ)) (Set.mem_range_self (ρ γ))
      obtain ⟨a,rfl⟩ := hi
      have mem : a ∈ Set.range j := by
        rw [cl]
        intro f hf van
        obtain ⟨P,e⟩ := (coord f).mp hf
        rw [← e a]
        apply hy
        rintro _ ⟨γ,rfl⟩
        exact (e (ρ γ)).trans (van (ρ γ) (Set.mem_range_self γ))
      obtain ⟨h,rfl⟩ := mem
      exact ⟨h,rfl⟩
  · intro h t
    have he : HolomorphicRepresentative d (fun a => entries (ι a) t) := by
      refine (coord _).mpr ⟨MvPolynomial.X t,?_⟩
      intro a
      rw [MvPolynomial.eval_X]
    exact hres h (fun a => entries (ι a) t) (Eventually.of_forall he.1)

end CoordinateComparison

variable [IsTopologicalGroup G] [FiniteDimensional ℂ E]

/-- The actual adjoint coefficients belong to the intrinsic coordinate
 algebra. Multiplication of adjoints gives both the translated derivative
 and the finite-dimensional space containing all right translates. -/
theorem adjointRepresentative (v : E) (l : E →ₗ[ℂ] ℂ) :
    HolomorphicRepresentative c (fun g => l (c.Ad g v)) := by
  constructor
  · intro g
    change DifferentiableAt ℂ (fun x : E => l (c.Ad (g * c.exp x) v)) 0
    simp_rw [ExpChart.Ad_mul c]
    let L : (E →L[ℂ] E) →L[ℂ] ℂ :=
      (LinearMap.toContinuousLinearMap l).comp
        ((c.Ad g).comp (ContinuousLinearMap.apply ℂ E v))
    exact (L.hasFDerivAt.comp (0 : E) (ExpChart.diffAd c).hasFDerivAt).differentiableAt
  · let F : E →ₗ[ℂ] (G → ℂ) :=
      LinearMap.pi (fun g : G => l.comp (c.Ad g).toLinearMap)
    refine ⟨LinearMap.range F, inferInstance, ?_⟩
    intro h
    refine ⟨c.Ad h v, ?_⟩
    funext g
    change l (c.Ad g (c.Ad h v)) = l (c.Ad (g * h) v)
    rw [ExpChart.Ad_mul c]

/-- Restrict the adjoint to the actual closure subgroup and apply the
 equivariant retraction obtained by the two averages. -/
private theorem liftFromClosure (ρ : Γ →* G) (S : Set G)
    (red : ReductiveLieSubgroup c S) (mem : ∀ γ, ρ γ ∈ S)
    (dense : ∀ (v : E) (l : E →ₗ[ℂ] ℂ),
      (∀ γ, l (c.Ad (ρ γ) v) = 0) → ∀ g ∈ S, l (c.Ad g v) = 0)
    (N : Submodule ℂ E) (stable : ∀ γ, ∀ v ∈ N, c.Ad (ρ γ) v ∈ N)
    (X : E) (fixed : ∀ γ, c.Ad (ρ γ) X - X ∈ N) :
    ∃ B : E, B - X ∈ N ∧ ∀ γ, c.Ad (ρ γ) B = B := by
  obtain ⟨H,grp,j,hj,cl,hres,hH⟩ := red
  have inj : Function.Injective j := hj.injective
  have pre (γ : Γ) : ρ γ ∈ Set.range j := by
    rw [cl]
    exact mem γ
  choose f hf using pre
  let σ : Γ →* H.carrier :=
    { toFun := f
      map_one' := inj (by rw [hf,map_one,map_one])
      map_mul' a b := inj (by rw [hf,map_mul,map_mul,hf,hf]) }
  let T : HolRep H E :=
    { act := fun h => (c.Ad (j h)).toLinearMap
      atOne := by
        intro v
        change c.Ad (j 1) v = v
        rw [map_one,ExpChart.Ad_one c]
      atMul := by
        intro a b v
        change c.Ad (j (a * b)) v = c.Ad (j a) (c.Ad (j b) v)
        rw [map_mul,ExpChart.Ad_mul c]
      hol := fun h v l => hres h (fun g => l (c.Ad g v))
        (Eventually.of_forall (adjointRepresentative c v l).1) }
  have eσ (a : Γ) (v : E) : T.act (σ a) v = c.Ad (ρ a) v := by
    change c.Ad (j (f a)) v = _
    rw [hf]
  have de (v : E) (l : E →ₗ[ℂ] ℂ)
      (h : ∀ a, l (T.act (σ a) v) = 0) (g : H.carrier) :
      l (T.act g v) = 0 := by
    have hg : j g ∈ S := by
      rw [← cl]
      exact Set.mem_range_self g
    have hρ (a : Γ) : l (c.Ad (ρ a) v) = 0 := by
      rw [← eσ a v]
      exact h a
    exact dense v l hρ (j g) hg
  obtain ⟨b,hb,eq⟩ := fixedClass hH T σ de N
    (fun a v hv => by rw [eσ]; exact stable a v hv) X
    (fun a => by rw [eσ]; exact fixed a)
  exact ⟨b,hb,fun a => by rw [← eσ]; exact eq a⟩

section MatrixTopology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V]

/-- For the alternative definition using matrix coordinates, it suffices
 to take the relative Zariski closure in G. The injective differential
 makes every adjoint coefficient the pullback of an explicit polynomial.
 This argument does not require a coordinate-ring comparison hypothesis. -/
theorem liftWithMatrixZariskiClosure (d : ExpChart G V) {n : ℕ}
    (ι : G →* LinearUnits n) (hinj : Function.Injective ι)
    (hol : DifferentiableAt ℂ (localRep d ι) 0) (ρ : Γ →* G)
    (red : ReductiveLieSubgroup d (ι ⁻¹' zarClosure (Set.range (ι.comp ρ))))
    (N : Submodule ℂ V) (stable : ∀ γ, ∀ v ∈ N, d.Ad (ρ γ) v ∈ N)
    (X : V) (fixed : ∀ γ, d.Ad (ρ γ) X - X ∈ N) :
    ∃ B : V, B - X ∈ N ∧ ∀ γ, d.Ad (ρ γ) B = B := by
  refine liftFromClosure d ρ _ red ?_ ?_ N stable X fixed
  · intro γ
    change ι (ρ γ) ∈ zarClosure (Set.range (ι.comp ρ))
    exact fun _ hp => hp ((ι.comp ρ) γ) (Set.mem_range_self γ)
  · intro v l h g hg
    change ι g ∈ zarClosure (Set.range (ι.comp ρ)) at hg
    let D := tangentRep d ι
    obtain ⟨p,hp⟩ := linearRetract D (tangent_injective d ι hinj hol)
    have value (a : G) :
        MvPolynomial.eval (entries (ι a)) (coeffPoly (D v) (l.comp p)) =
          l (d.Ad a v) := by
      rw [eval_coeffPoly]
      change l (p (conjugate (ι a) (tangentRep d ι v))) = _
      rw [← tangent_ad d ι hol]
      exact congrArg l (hp (d.Ad a v))
    rw [← value g]
    apply hg
    rintro _ ⟨γ,rfl⟩
    exact (value (ρ γ)).trans (h γ)

end MatrixTopology

/-- Fixed-class lifting for reductive monodromy, Li–Sheng, lines 314,
 1052 and the bounded-displacement step for Theorem 5.16. Only the
 Zariski closure in G needs to be reductive. The proof applies directly
 in the Lie algebra of the exponential chart. -/
theorem reductiveFixedClassLift (ρ : Γ →* G)
    (red : ReductiveLieSubgroup c (groupZariskiClosure c (Set.range ρ)))
    (N : Submodule ℂ E) (stable : ∀ γ, ∀ v ∈ N, c.Ad (ρ γ) v ∈ N)
    (X : E) (fixed : ∀ γ, c.Ad (ρ γ) X - X ∈ N) :
    ∃ B : E, B - X ∈ N ∧ ∀ γ, c.Ad (ρ γ) B = B := by
  refine liftFromClosure c ρ _ red ?_ ?_ N stable X fixed
  · intro γ
    exact fun _ _ hf => hf (ρ γ) (Set.mem_range_self γ)
  · intro v l h g hg
    apply hg (fun a => l (c.Ad a v)) (adjointRepresentative c v l)
    rintro _ ⟨γ,rfl⟩
    exact h γ

end ComplexFiberBundle.Algebra.LieGroups.FixedClassLift
end
