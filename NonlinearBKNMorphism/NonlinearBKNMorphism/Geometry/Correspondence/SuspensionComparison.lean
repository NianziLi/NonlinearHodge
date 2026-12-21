import NonlinearBKNMorphism.Geometry.Correspondence.SuspensionMorphism
import NonlinearBKNMorphism.Geometry.Correspondence.Admissible
import NonlinearBKNMorphism.Geometry.Correspondence.GlobalGraph

/-!
# Comparing equivariant maps with flat maps between geometric bundles

Use a connected smooth realization of the path classes and a flat product
atlas on each bundle. Equivariance descends the map, while preservation
of the horizontal lifts forces the fiber-coordinate expression of a map
to be constant in the covering variable. This identifies the two sets
of morphisms and gives the inclusion and projective comparison in §6.
-/

noncomputable section
open scoped Manifold Topology ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21
open Filter
namespace NonlinearBKNMorphism.Graphs.Suspension

universe u v w z z' v'
local instance realModel (Y : ComplexManifold.{u}) : NormedSpace ℝ Y.model :=
  NormedSpace.restrictScalars ℝ ℂ Y.model
local instance realTower (Y : ComplexManifold.{u}) : IsScalarTower ℝ ℂ Y.model :=
  IsScalarTower.restrictScalars ℝ ℂ Y.model

variable {K : KahlerBase.{u}} {L M : ReductiveOfKahlerType K}
    {B V W : Type u} {X : Type v} {Z : Type v'} {S : Type w}
    {Y : Type z} {T : Type z'}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
    [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
    [ChartedSpace (B × W) Z] [IsManifold 𝓘(ℝ, B × W) ∞ Z]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
    [TopologicalSpace T] [T2Space T] [SecondCountableTopology T]
    [ChartedSpace W T] [IsManifold 𝓘(ℝ, W) ∞ T]
    {P : ComplexFiberBundleOver B V X S Y}
    {Q : ComplexFiberBundleOver B W Z S T}
    {H : Horizontal P} {G : Horizontal Q}
    {R : Type*} [TopologicalSpace R] [ChartedSpace B R]


variable {D : CoverAtlas K B R S}

namespace Development

variable (d : Development D L H) (c : Development D M G)


/-- Transport the diagonal-quotient map along the two bundle identifications. -/
def transport (f : FlatMorphism L M) (x : X) : Z :=
  c.e (f.onTotal (d.e.symm x))

theorem transport_apply (f : FlatMorphism L M) (p : R) (y : L.Y.carrier) :
    d.transport c f (d.showPoint p y) = c.showPoint p (f.ψ y) := by
  simp only [transport, showPoint, CoverAtlas.display, d.e.symm_apply_apply, f.onTotal_bracket]

def descend (f : FlatMorphism L M) : SmoothMorphism P Q where
  map := d.transport c f
  smooth := by
    intro x
    obtain ⟨p,y,rfl⟩ := d.onto x
    have h : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (D.branch p) (P.f (d.showPoint p y)) := by
      rw [show P.f (d.showPoint p y) = D.π p from d.over p y]
      exact D.local_smooth p
    have he : d.transport c f =ᶠ[𝓝 (d.showPoint p y)]
        Function.uncurry c.showPoint ∘
          (fun a => ((D.branch p ∘ P.f) a, (f.ψ ∘ d.read p) a)) := by
      filter_upwards [d.representative p y] with a ha
      exact (congrArg (d.transport c f) ha.symm).trans (d.transport_apply c f _ _)
    exact ((c.smooth _).comp _ ((h.comp _ (P.smooth _)).prodMk
      ((real_smooth f.ψ.holomorphic _).comp _ (d.regular p y)))).congr_of_eventuallyEq he
  «over» := by
    funext x
    obtain ⟨p,y,rfl⟩ := d.onto x
    rw [Function.comp_apply, d.transport_apply]
    exact (c.over p _).trans (d.over p y).symm

theorem descend_apply (f : FlatMorphism L M) (p : R) (y : L.Y.carrier) :
    (d.descend c f).map (d.showPoint p y) = c.showPoint p (f.ψ y) := d.transport_apply c f p y

theorem descend_fiberwise (f : FlatMorphism L M) : (d.descend c f).FiberwiseHolomorphic := by
  intro x
  obtain ⟨p,y,rfl⟩ := d.onto x
  exact (d.fiber_test c (d.descend c f) p
    ((real_smooth f.ψ.holomorphic).mdifferentiable (by decide))
    (d.descend_apply c f p)).mpr f.ψ.holomorphic y

theorem descend_flat (f : FlatMorphism L M) : (d.descend c f).IsFlat H G := by
  intro x b
  obtain ⟨p,y,rfl⟩ := d.onto x
  obtain ⟨v,rfl⟩ := base_onto (D := D) p b
  have hh : (d.descend c f).map ∘ (fun q => d.showPoint q y) =
      fun q => c.showPoint q (f.ψ y) := funext fun q => d.descend_apply c f q y
  have h := mfderiv_comp p ((d.descend c f).smooth.mdifferentiable (by decide)
    (d.showPoint p y)) ((d.base_smooth p y).mdifferentiableAt (by decide))
  rw [hh] at h
  have hd : (d.descend c f).d (d.showPoint p y)
      (mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B × V) (fun q => d.showPoint q y) p v) =
      G.lift (c.showPoint p (f.ψ y)) (mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B) D.π p v) :=
    (DFunLike.congr_fun h.symm v).trans (c.parallel p (f.ψ y) v)
  unfold showPoint at *
  rw [d.parallel] at hd
  exact hd.trans (congrArg (fun z => G.lift z (mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B) D.π p v))
    (d.descend_apply c f p y).symm)


/-- On the cover we can read off a family of maps before imposing
horizontality. The reading map is taken only over the relevant fiber. -/
def coordinates (F : SmoothMorphism P Q) (p : R) (y : L.Y.carrier) : M.Y.carrier :=
  c.read p (F.map (d.showPoint p y))

theorem coordinates_apply (F : SmoothMorphism P Q) (p : R) (y : L.Y.carrier) :
    F.map (d.showPoint p y) = c.showPoint p (d.coordinates c F p y) :=
  (c.show_read p _ ((F.over_apply _).trans (d.over p y))).symm

theorem read_smooth (F : SmoothMorphism P Q) (p : R) (y : L.Y.carrier) :
    ContMDiffAt 𝓘(ℝ,B × W) 𝓘(ℝ,M.Y.model) ∞ (c.read p) (F.map (d.showPoint p y)) := by
  rw [d.coordinates_apply c F p y]
  exact c.regular p _

theorem coordinates_holomorphic (F : SmoothMorphism P Q) (hf : F.FiberwiseHolomorphic)
    (p : R) : MDifferentiable 𝓘(ℂ,L.Y.model) 𝓘(ℂ,M.Y.model) (d.coordinates c F p) := by
  have h : MDifferentiable 𝓘(ℝ,L.Y.model) 𝓘(ℝ,M.Y.model) (d.coordinates c F p) := fun y =>
    ((d.read_smooth c F p y).comp y ((F.smooth _).comp y (d.fiber_smooth p y))).mdifferentiableAt
      (by decide)
  exact (d.fiber_test c F p h (d.coordinates_apply c F p)).mp (fun y => hf _)

theorem coordinates_germ (F : SmoothMorphism P Q) (p : R) (y : L.Y.carrier) :
    (fun q => d.coordinates c F q y) =ᶠ[𝓝 p] c.read p ∘ F.map ∘ (fun q => d.showPoint q y) := by
  filter_upwards [c.inverse p] with q hq
  simp only [Function.comp_apply]
  rw [d.coordinates_apply c F q y]
  exact (hq _).symm

theorem coordinates_mdiff (F : SmoothMorphism P Q) (y : L.Y.carrier) :
    MDifferentiable 𝓘(ℝ,B) 𝓘(ℝ,M.Y.model) (fun p => d.coordinates c F p y) := by
  intro p
  exact (((d.read_smooth c F p y).comp p ((F.smooth _).comp p (d.base_smooth p y))).mdifferentiableAt
    (by decide)).congr_of_eventuallyEq (d.coordinates_germ c F p y)


/-- The fiber coordinate is constant along each horizontal sheet. -/
theorem read_horizontal (p : R) (x : Z) (hx : Q.f x = D.π p) (v : B) :
    mfderiv 𝓘(ℝ,B × W) 𝓘(ℝ,M.Y.model) (c.read p) x
      (G.lift x (mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B) D.π p v)) = 0 := by
  obtain ⟨z,rfl⟩ := c.at_fiber p x hx
  have he : c.read p ∘ (fun q => c.showPoint q z) =ᶠ[𝓝 p] (fun _ => z) :=
    (c.inverse p).mono fun _ hq => hq z
  have e := he.mfderiv_eq (I := 𝓘(ℝ,B)) (I' := 𝓘(ℝ,M.Y.model))
  have hr : MDifferentiableAt 𝓘(ℝ,B × W) 𝓘(ℝ,M.Y.model) (c.read p) (c.showPoint p z) :=
    (c.regular p z).mdifferentiableAt (by decide)
  rw [mfderiv_comp p hr ((c.base_smooth p z).mdifferentiableAt (by decide)), mfderiv_const] at e
  unfold showPoint at *
  rw [← c.parallel]
  exact DFunLike.congr_fun e v

theorem coordinates_zero (F : SmoothMorphism P Q) (hf : F.IsFlat H G)
    (y : L.Y.carrier) (p : R) :
    mfderiv 𝓘(ℝ,B) 𝓘(ℝ,M.Y.model) (fun q => d.coordinates c F q y) p = 0 := by
  have e := (d.coordinates_germ c F p y).mfderiv_eq (I := 𝓘(ℝ,B)) (I' := 𝓘(ℝ,M.Y.model))
  have hb := (d.base_smooth p y).mdifferentiableAt (by decide)
  have hF := F.smooth.mdifferentiable (by decide) (d.showPoint p y)
  have hr := (d.read_smooth c F p y).mdifferentiableAt (by decide)
  rw [mfderiv_comp p hr (hF.comp p hb), mfderiv_comp p hF hb] at e
  apply ContinuousLinearMap.ext
  intro v
  refine (DFunLike.congr_fun e v).trans ?_
  change mfderiv 𝓘(ℝ,B × W) 𝓘(ℝ,M.Y.model) (c.read p) (F.map (d.showPoint p y))
    (F.d (d.showPoint p y) (mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B × V) (fun q => d.showPoint q y) p v)) = 0
  have h := (congrArg (F.d (d.showPoint p y)) (d.parallel p y v)).trans
    (hf (d.showPoint p y) _)
  exact (congrArg (mfderiv 𝓘(ℝ,B × W) 𝓘(ℝ,M.Y.model) (c.read p)
      (F.map (d.showPoint p y))) h).trans
    (c.read_horizontal p _ ((F.over_apply _).trans (d.over p y)) v)


open CategoryTheory in
def seed (D : CoverAtlas K B R S) : R := D.label.symm ⟨K.s₀, 𝟙 _⟩

theorem descend_injective : Function.Injective (d.descend c) := by
  intro f g he
  have hψ : f.ψ = g.ψ := by
    apply ComplexManifold.HolomorphicMap.ext
    intro y
    apply c.injective (seed D)
    rw [← d.descend_apply c f, ← d.descend_apply c g, he]
  cases f
  cases g
  cases hψ
  rfl

def flatEmbedding : FlatMorphism L M ↪
    {F : SmoothMorphism P Q // F.FiberwiseHolomorphic ∧ F.IsFlat H G} where
  toFun f := ⟨d.descend c f, d.descend_fiberwise c f, d.descend_flat c f⟩
  inj' _ _ h := d.descend_injective c (congrArg Subtype.val h)

/-- The inclusion in Theorem 1.13. No projective hypothesis is needed. -/
def admissibleEmbedding : Admissible.Hom L M ↪
    {F : SmoothMorphism P Q // F.FiberwiseHolomorphic ∧ F.IsFlat H G} :=
  Admissible.inclusion.trans (d.flatEmbedding c)

variable [IsManifold 𝓘(ℝ,B) 1 R] [PreconnectedSpace R]

theorem coordinates_constant (F : SmoothMorphism P Q) (hf : F.IsFlat H G)
    (y : L.Y.carrier) (p q : R) : d.coordinates c F p y = d.coordinates c F q y :=
  (locally_constant (d.coordinates_mdiff c F y)
    (d.coordinates_zero c F hf y)).apply_eq_of_preconnectedSpace p q


/-- The coordinate map at a reference lift, viewed on the whole cover. -/
theorem formula (F : SmoothMorphism P Q) (hf : F.IsFlat H G)
    (p q : R) (y : L.Y.carrier) :
    F.map (d.showPoint q y) = c.showPoint q (d.coordinates c F p y) :=
  (d.coordinates_apply c F q y).trans
    (congrArg (c.showPoint q) (d.coordinates_constant c F hf y q p))

theorem equivariant (F : SmoothMorphism P Q) (hf : F.IsFlat H G)
    (p : R) (γ : K.PiOne) (y : L.Y.carrier) :
    d.coordinates c F p (L.act (L.ρ γ) y) = M.act (M.ρ γ) (d.coordinates c F p y) := by
  let q := D.label.symm (K.deck γ (D.label p))
  apply c.injective q
  exact (d.formula c F hf p q _).symm.trans
    ((congrArg F.map (d.deck p γ y).symm).trans
      ((d.coordinates_apply c F p y).trans (c.deck p γ _)))

def recover (F : SmoothMorphism P Q) (h : F.FiberwiseHolomorphic ∧ F.IsFlat H G) :
    FlatMorphism L M where
  ψ := ⟨d.coordinates c F (seed D), d.coordinates_holomorphic c F h.1 (seed D)⟩
  equivariant := d.equivariant c F h.2 (seed D)

theorem descend_recover (F : SmoothMorphism P Q)
    (h : F.FiberwiseHolomorphic ∧ F.IsFlat H G) :
    d.descend c (d.recover c F h) = F := by
  have he : (d.descend c (d.recover c F h)).map = F.map := by
    funext x
    obtain ⟨p,y,rfl⟩ := d.onto x
    rw [d.descend_apply]
    exact (d.formula c F h.2 (seed D) p y).symm
  generalize d.descend c (d.recover c F h) = U at *
  cases U
  cases F
  cases he
  rfl

def flatEquiv : FlatMorphism L M ≃
    {F : SmoothMorphism P Q // F.FiberwiseHolomorphic ∧ F.IsFlat H G} where
  toFun := d.flatEmbedding c
  invFun F := d.recover c F.val F.property
  left_inv _ := d.descend_injective c (d.descend_recover c _ _)
  right_inv F := Subtype.ext (d.descend_recover c F.val F.property)

open ComplexFiberBundle.Geometry.FlatBundles.JointAuxiliary

/-- In the projective case the inclusion is an equivalence, for the
supplied algebraic presentations and their analytic comparisons. -/
def projectiveEquiv (A : AlgebraicFiber L) (B' : AlgebraicFiber M)
    (a : ProjectiveFiber A) (b : ProjectiveFiber B') :
    Admissible.Hom L M ≃ {F : SmoothMorphism P Q // F.FiberwiseHolomorphic ∧ F.IsFlat H G} :=
  (Admissible.projectiveEquiv A B' a b).trans (d.flatEquiv c)

theorem projective_eq_inclusion (A : AlgebraicFiber L) (B' : AlgebraicFiber M)
    (a : ProjectiveFiber A) (b : ProjectiveFiber B') (f : Admissible.Hom L M) :
    d.projectiveEquiv c A B' a b f = d.admissibleEmbedding c f := rfl


section DegreeZero
open MeasureTheory Coupling Transgression SmoothMorphism Bochner

variable {I : TotalJ P} {J : TotalJ Q} {θ : HiggsTensor P} {η : HiggsTensor Q}
    {metric : GraphMetric P Q I}
    {ω₁ : (x : X) → RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ}
    {ω₂ : (z : Z) → RealT B W z →ₗ[ℝ] RealT B W z →ₗ[ℝ] ℝ}
    {A₁ : X → Type*} [∀ x, LieRing (A₁ x)] [∀ x, LieAlgebra ℂ (A₁ x)] [∀ x, Module ℝ (A₁ x)]
    {A₂ : Z → Type*} [∀ z, LieRing (A₂ z)] [∀ z, LieAlgebra ℂ (A₂ z)] [∀ z, Module ℝ (A₂ z)]

variable [MeasurableSpace X] [OpensMeasurableSpace X] [CompactSpace X]
    [MeasurableSpace (B × V)] [BorelSpace (B × V)] [FiniteDimensional ℝ B]
    {μ : Measure X} {ν : Measure (B × V)} [Measure.IsAddHaarMeasure ν]
    (atlas : VolumeAtlas μ ν)
    {a : ℕ} (b : S → Module.Basis (Fin a) ℂ B)
    (jac : ∀ i, ContinuousOn (atlas.patch i).jac (atlas.patch i).chart.source)
    (cm : ContinuousForm (B × V) (fun y => (metric.source y).realPart))
    (r : ContinuousData I θ H ω₁) (s : ContinuousData J η G ω₂)
    (p : FactorData I θ H metric.first (firstModel metric) ω₁ 0 A₁)
    (q : FactorData J η G metric.second (secondModel metric) ω₂ 0 A₂)
    (hn : 0 < sourceDim B V)
    (O : ∀ f : SmoothMorphism P Q, ∀ h : f.FiberwiseHolomorphic, f.IsFlat H G →
      f.HorizontalData h p q b ν)

/-- The admissible locus of Theorem 1.13 inside the degree-zero Higgs
morphisms. On representatives it is the original quotient map. -/
def admissibleHiggsEmbedding : Admissible.Hom L M ↪
    {f : SmoothMorphism P Q // f.HiggsOfDegreeZero J θ η H G metric ω₁ ω₂ μ} :=
  (d.admissibleEmbedding c).trans (graphDegreeZeroEquiv atlas b jac cm r s p q hn O).toEmbedding

omit [IsManifold 𝓘(ℝ,B) 1 R] [PreconnectedSpace R] in
theorem admissibleHiggs_apply (f : Admissible.Hom L M) (t : R) (y : L.Y.carrier) :
    (d.admissibleHiggsEmbedding c atlas b jac cm r s p q hn O f).val.map (d.showPoint t y) =
      c.showPoint t (f.val.ψ y) := d.descend_apply c f.val t y

/-- Under the projective comparison hypotheses the image is all the
Higgs morphisms of degree zero. -/
def projectiveHiggsEquiv (A : AlgebraicFiber L) (B' : AlgebraicFiber M)
    (a₁ : ProjectiveFiber A) (a₂ : ProjectiveFiber B') :
    Admissible.Hom L M ≃
      {f : SmoothMorphism P Q // f.HiggsOfDegreeZero J θ η H G metric ω₁ ω₂ μ} :=
  (d.projectiveEquiv c A B' a₁ a₂).trans (graphDegreeZeroEquiv atlas b jac cm r s p q hn O)

theorem projectiveHiggs_eq_inclusion (A : AlgebraicFiber L) (B' : AlgebraicFiber M)
    (a₁ : ProjectiveFiber A) (a₂ : ProjectiveFiber B') (f : Admissible.Hom L M) :
    d.projectiveHiggsEquiv c atlas b jac cm r s p q hn O A B' a₁ a₂ f =
      d.admissibleHiggsEmbedding c atlas b jac cm r s p q hn O f := rfl
end DegreeZero

end Development
end NonlinearBKNMorphism.Graphs.Suspension
