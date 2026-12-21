import NonlinearBKNMorphism.Algebra.LieTheory.InfinitesimalAction
import NonlinearBKNMorphism.Algebra.LieTheory.HolomorphicActionCharts
import Mathlib.Geometry.Manifold.ContMDiff.Defs

/-
Source: Associated bundles, Lemma 2.30 (lem:b_rel_holo_associated),
line 986 of the supplied nonlinear Hodge paper.

We use the product-coordinate criterion from the proof. A pair (u,w)
represents the complexified tangent vector with holomorphic component u
and antiholomorphic component conjugate(w). Thus the two stored vertical
coefficients are tested for holomorphy before conjugation.

The associated bundle is the orbit quotient of P × Y. We compute the
real differential of its quotient map in principal product coordinates
and then take the two Wirtinger components. The centered charts and the
regularity theorem for infinitesimal actions are from PaperGeometry.

The orbit derivative is transported along the right identity law to
place both summands of the principal chart velocity in the same tangent
space.
-/

noncomputable section

open Filter
open scoped ContDiff Manifold Topology
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.AssociatedHiggs

namespace NzLean.ComplexGeometry.AssociatedBundle

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

universe u

section Action

variable (G Y : ComplexManifold.{u}) [Group G.carrier]
  [MulAction G.carrier Y.carrier]

/-- The given left action of the complex Lie group on the model fiber. -/
def HolomorphicAction : Prop :=
  MDifferentiable (ModelWithCorners.prod 𝓘(ℂ,G.model) 𝓘(ℂ,Y.model))
    𝓘(ℂ,Y.model) (fun p : G.carrier × Y.carrier => p.1 • p.2)

/-- Joint holomorphy near the identity and every point of a fixed
fiber chart. This extends the centered calculation to its full target. -/
theorem actionNear (h : HolomorphicAction G Y) (y : Y.carrier) (z : Y.model)
    (hz : z ∈ centeredTarget Y y) :
    ∀ᶠ p in 𝓝 ((0 : G.model),z), DifferentiableAt ℂ (localAction G Y y) p := by
  unfold HolomorphicAction at h
  let m : G.model × Y.model → Y.carrier :=
    fun p => decode G 1 p.1 • decode Y y p.2
  have dm (p : G.model × Y.model)
      (hp : p.1 ∈ centeredTarget G (1 : G.carrier))
      (hq : p.2 ∈ centeredTarget Y y) :
      MDifferentiableAt 𝓘(ℂ,G.model × Y.model) 𝓘(ℂ,Y.model) m p := by
    have da := (decode_hol G hp).comp p
      (ContinuousLinearMap.fst ℂ G.model Y.model).differentiableAt.mdifferentiableAt
    have db := (decode_hol Y hq).comp p
      (ContinuousLinearMap.snd ℂ G.model Y.model).differentiableAt.mdifferentiableAt
    exact (h _).comp p (da.prodMk db)
  have root : m (0,z) ∈ (chartAt Y.model y).source := by
    change decode G 1 0 • decode Y y z ∈ (chartAt Y.model y).source
    rw [decode_zero,one_smul]
    have hm : z + chartAt Y.model y y ∈ (chartAt Y.model y).target := hz
    exact (chartAt Y.model y).symm.map_source hm
  have mc : ContinuousAt m ((0 : G.model),z) :=
    (dm (0,z) (zero_mem_centeredTarget G 1) hz).continuousAt
  have ng := (centeredTarget_open G (1 : G.carrier)).mem_nhds
    (zero_mem_centeredTarget G 1)
  have ny := (centeredTarget_open Y y).mem_nhds hz
  filter_upwards [continuous_fst.continuousAt ng,continuous_snd.continuousAt ny,
    mc ((chartAt Y.model y).open_source.mem_nhds root)] with p hp hq hr
  exact mdifferentiableAt_iff_differentiableAt.mp
    ((encode_hol Y hr).comp p (dm p hp hq))

end Action

section Coefficients

variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℂ L]
  [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Wirtinger coefficients computed from the values on v and i v. -/
def coeff10 (x y : V) : V := (2 : ℂ)⁻¹ • (x - Complex.I • y)

def coeff01 (x y : V) : V := (2 : ℂ)⁻¹ • (x + Complex.I • y)

theorem coeff10_base (v : V) : coeff10 v (Complex.I • v) = v := by
  unfold coeff10
  rw [smul_smul,Complex.I_mul_I,neg_one_smul,sub_neg_eq_add,
    ← two_smul ℂ v,smul_smul,inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0),
    one_smul]

theorem coeff01_base (v : V) : coeff01 v (Complex.I • v) = 0 := by
  unfold coeff01
  rw [smul_smul,Complex.I_mul_I,neg_one_smul,add_neg_cancel,smul_zero]

theorem coeff10_map (T : L →ₗ[ℂ] V) (a b : L) :
    coeff10 (T a) (T b) = T (coeff10 a b) := by
  unfold coeff10
  rw [map_smul,map_sub,map_smul]

theorem coeff01_map (T : L →ₗ[ℂ] V) (a b : L) :
    coeff01 (T a) (T b) = T (coeff01 a b) := by
  unfold coeff01
  rw [map_smul,map_add,map_smul]

/-- The minus sign comes from the group velocity of the horizontal
lift in the chart of a right principal bundle. -/
def tau (act : L × V → V) (z : V) : L →ₗ[ℂ] V :=
  -((fderiv ℂ act (0,z)).toLinearMap.comp (LinearMap.inl ℂ L V))

theorem horizontalSign (act : L × V → V) (z : V) (a : L) :
    fderiv ℂ act (0,z) (-a,0) = tau act z a := by
  change fderiv ℂ act (0,z) (-a,0) = -(fderiv ℂ act (0,z) (a,0))
  have e : (-a,(0 : V)) = -(a,(0 : V)) := by
    change (-a,(0 : V)) = (-a,-(0 : V))
    rw [neg_zero]
  rw [e,map_neg]

/-- The inclusion of the infinitesimal action in holomorphic vector
fields, using the joint derivative theorem of InfinitesimalAction. -/
theorem tauRegular [FiniteDimensional ℂ L] [FiniteDimensional ℂ V]
    (act : L × V → V) (a : L) (z : V)
    (h : ∀ᶠ p in 𝓝 ((0 : L),z), DifferentiableAt ℂ act p) :
    DifferentiableAt ℂ (fun w => tau act w a) z := by
  obtain ⟨W,sub,op,mem⟩ := mem_nhds_iff.mp
    (show {p | DifferentiableAt ℂ act p} ∈ 𝓝 ((0 : L),z) from h)
  have hact : DifferentiableOn ℂ act W := by
    intro p hp
    exact (show DifferentiableAt ℂ act p from sub hp).differentiableWithinAt
  have hd := fundamental_differentiableAt act (0 : V) z (fun _ : V => a)
    op mem hact (differentiableAt_const a)
  have di : DifferentiableAt ℂ (fun w : V => ((0 : V),w)) z :=
    (differentiableAt_const (0 : V)).prodMk differentiableAt_id
  change DifferentiableAt ℂ (fun w => -(fundamental act w a)) z
  exact (hd.comp z di).neg

end Coefficients

/-- Differentiate the product-coordinate map (b,w) ↦ (b,F(w)). -/
theorem productDerivative {B W V : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : W → V} {T : W →L[ℝ] V} {w : W}
    (h : HasFDerivAt F T w) (v : B) (a : W) :
    fderiv ℝ (fun p : B × W => (p.1,F p.2)) ((0 : B),w) (v,a) =
      (v,T a) := by
  have hf : HasFDerivAt (fun p : B × W => p.1)
      (ContinuousLinearMap.fst ℝ B W) ((0 : B),w) :=
    (ContinuousLinearMap.fst ℝ B W).hasFDerivAt
  have hs : HasFDerivAt (fun p : B × W => p.2)
      (ContinuousLinearMap.snd ℝ B W) ((0 : B),w) :=
    (ContinuousLinearMap.snd ℝ B W).hasFDerivAt
  have hp := hf.prodMk (h.comp ((0 : B),w) hs)
  exact congrArg (fun R : (B × W) →L[ℝ] (B × V) => R (v,a)) hp.fderiv

/-- A smooth principal product chart about s. Its section and group
coordinate give inverse maps on the indicated open set. -/
structure ProductChart (S G : ComplexManifold.{u}) (P E : Type u)
    [NormedSpace ℝ S.model] [NormedSpace ℝ G.model]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace P] [ChartedSpace E P]
    (proj : P → S.carrier) (right : P → G.carrier → P) (s : S.carrier) where
  dom : Set S.carrier
  open_dom : IsOpen dom
  mem : s ∈ dom
  sec : S.carrier → P
  coord : P → G.carrier
  smooth_sec : ContMDiffOn 𝓘(ℝ,S.model) 𝓘(ℝ,E) ∞ sec dom
  smooth_coord : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,G.model) ∞ coord (proj ⁻¹' dom)
  over : ∀ t ∈ dom, proj (sec t) = t
  coord_sec : ∀ t ∈ dom, ∀ g : G.carrier, coord (right (sec t) g) = g
  recover : ∀ p : P, proj p ∈ dom → right (sec (proj p)) (coord p) = p

/-- A smooth principal bundle with complex Lie structure group. -/
structure Principal (S G : ComplexManifold.{u}) (P E : Type u)
    [Group G.carrier]
    [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace P] [ChartedSpace E P] where
  smoothTotal : IsManifold 𝓘(ℝ,E) ∞ P
  holMul : MDifferentiable (ModelWithCorners.prod 𝓘(ℂ,G.model) 𝓘(ℂ,G.model))
    𝓘(ℂ,G.model) (fun p : G.carrier × G.carrier => p.1 * p.2)
  holInv : MDifferentiable 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) (fun g : G.carrier => g⁻¹)
  proj : P → S.carrier
  right : P → G.carrier → P
  smoothProj : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,S.model) ∞ proj
  smoothRight : ContMDiff (ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,G.model))
    𝓘(ℝ,E) ∞ (fun p : P × G.carrier => right p.1 p.2)
  right_one : ∀ p, right p 1 = p
  right_mul : ∀ p g k, right (right p g) k = right p (g * k)
  over : ∀ p g, proj (right p g) = proj p
  charts : ∀ s, Nonempty (ProductChart S G P E proj right s)

variable {S G : ComplexManifold.{u}} {P E : Type u}
  [Group G.carrier]
  [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
  [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace P] [ChartedSpace E P]

abbrev Frame (D : Principal S G P E) (s : S.carrier) :=
  ProductChart S G P E D.proj D.right s

/-- Use the same smooth section at another point of its domain. -/
def atBase (D : Principal S G P E) (s : S.carrier) (c : Frame D s)
    (t : S.carrier) (ht : t ∈ c.dom) : Frame D t :=
  ⟨c.dom,c.open_dom,ht,c.sec,c.coord,c.smooth_sec,c.smooth_coord,
    c.over,c.coord_sec,c.recover⟩

/-- The fundamental vertical vector at p is the derivative at the identity
of g ↦ p·g. Its original codomain is the tangent space at p·1.
The right identity transports that vector to the tangent space at p. -/
def verticalVelocity (D : Principal S G P E) (p : P) (a : G.model) :
    TangentSpace 𝓘(ℝ,E) p :=
  cast (congrArg (fun r : P => TangentSpace 𝓘(ℝ,E) r) (D.right_one p))
    (mfderiv 𝓘(ℝ,G.model) 𝓘(ℝ,E) (D.right p) (1 : G.carrier) a)

/-- A smooth principal connection form with values in the tangent model
at the identity. The derivative of conjugation is the adjoint action. -/
structure PrincipalConnection (D : Principal S G P E) where
  omega : ∀ p : P, TangentSpace 𝓘(ℝ,E) p →L[ℝ] G.model
  smooth : ∀ p : P, ContDiffOn ℝ ∞
    (fun w : E => ((omega ((chartAt E p).symm w)).comp
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p).symm w) : E →L[ℝ] G.model))
    (chartAt E p).target
  reproduces : ∀ (p : P) (a : G.model),
    omega p (verticalVelocity D p a) = a
  equivariant : ∀ (p : P) (g : G.carrier) (v : TangentSpace 𝓘(ℝ,E) p),
    omega (D.right p g)
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (fun x => D.right x g) p v) =
    mfderiv 𝓘(ℝ,G.model) 𝓘(ℝ,G.model) (fun k : G.carrier => g⁻¹ * k * g)
      (1 : G.carrier) (omega p v)

/-- Pull the principal connection form back along the local section. -/
def sectionForm (D : Principal S G P E) (A : PrincipalConnection D)
    (s : S.carrier) (c : Frame D s) : S.model →L[ℝ] G.model :=
  (A.omega (c.sec s)).comp (mfderiv 𝓘(ℝ,S.model) 𝓘(ℝ,E) c.sec s)

/-- The section and group velocities in the principal chart at (s,e). -/
def chartVelocity (D : Principal S G P E) (s : S.carrier) (c : Frame D s)
    (v : S.model) (a : G.model) : TangentSpace 𝓘(ℝ,E) (c.sec s) :=
  mfderiv 𝓘(ℝ,S.model) 𝓘(ℝ,E) c.sec s v +
    verticalVelocity D (c.sec s) a

/-- Solve the equation defining the kernel of the connection form. -/
theorem horizontal_iff (D : Principal S G P E) (A : PrincipalConnection D)
    (s : S.carrier) (c : Frame D s) (v : S.model) (a : G.model) :
    A.omega (c.sec s) (chartVelocity D s c v a) = 0 ↔
      a = -sectionForm D A s c v := by
  unfold chartVelocity
  rw [map_add,A.reproduces]
  change sectionForm D A s c v + a = 0 ↔ a = -sectionForm D A s c v
  constructor
  · intro h
    exact add_left_cancel (h.trans (add_neg_cancel (sectionForm D A s c v)).symm)
  · intro h
    rw [h,add_neg_cancel]

def horizontalPart (D : Principal S G P E) (A : PrincipalConnection D)
    (s : S.carrier) (c : Frame D s) (v : S.model) :
    {a : G.model // A.omega (c.sec s) (chartVelocity D s c v a) = 0} :=
  ⟨-sectionForm D A s c v,(horizontal_iff D A s c v _).mpr rfl⟩

variable (D : Principal S G P E) (Y : ComplexManifold.{u})
  [MulAction G.carrier Y.carrier]

/-- The orbit relation (p,y) ∼ (pg,g⁻¹y). -/
def orbit : Setoid (P × Y.carrier) where
  r a b := ∃ g : G.carrier, D.right a.1 g = b.1 ∧ g • b.2 = a.2
  iseqv := by
    constructor
    · intro a
      exact ⟨1,D.right_one _,one_smul G.carrier _⟩
    · intro a b h
      obtain ⟨g,hp,hy⟩ := h
      refine ⟨g⁻¹,?_,?_⟩
      · rw [← hp,D.right_mul,mul_inv_cancel,D.right_one]
      · rw [← hy,← mul_smul,inv_mul_cancel,one_smul]
    · intro a b c hab hbc
      obtain ⟨g,hg,yg⟩ := hab
      obtain ⟨k,hk,yk⟩ := hbc
      refine ⟨g * k,?_,?_⟩
      · rw [← D.right_mul,hg,hk]
      · rw [mul_smul,yk,yg]

abbrev Total := Quotient (orbit D Y)

def q (p : P) (y : Y.carrier) : Total D Y :=
  Quotient.mk (orbit D Y) (p,y)

def f : Total D Y → S.carrier :=
  Quotient.lift (fun w : P × Y.carrier => D.proj w.1) (by
    intro a b h
    change ∃ g : G.carrier, D.right a.1 g = b.1 ∧ g • b.2 = a.2 at h
    obtain ⟨g,hp,_⟩ := h
    exact (D.over a.1 g).symm.trans (congrArg D.proj hp))

abbrev Fiber (s : S.carrier) := {x : Total D Y // f D Y x = s}

def sectionPoint (s : S.carrier) (c : Frame D s) (y : Y.carrier) : Fiber D Y s :=
  ⟨q D Y (c.sec s) y,c.over s c.mem⟩

theorem sectionPoint_bijective (s : S.carrier) (c : Frame D s) :
    Function.Bijective (sectionPoint D Y s c) := by
  constructor
  · intro y z he
    have eq : Quotient.mk (orbit D Y) (c.sec s,y) =
        Quotient.mk (orbit D Y) (c.sec s,z) := congrArg Subtype.val he
    have hr := Quotient.exact eq
    change ∃ g : G.carrier, D.right (c.sec s) g = c.sec s ∧ g • z = y at hr
    obtain ⟨g,hg,hy⟩ := hr
    have h1 : g = 1 := by
      calc
        g = c.coord (D.right (c.sec s) g) := (c.coord_sec s c.mem g).symm
        _ = c.coord (D.right (c.sec s) 1) :=
          congrArg c.coord (hg.trans (D.right_one _).symm)
        _ = 1 := c.coord_sec s c.mem 1
    rw [h1,one_smul] at hy
    exact hy.symm
  · intro x
    rcases x with ⟨x,hx⟩
    obtain ⟨⟨p,y⟩,he⟩ := Quotient.exists_rep x
    subst x
    change D.proj p = s at hx
    have inside : D.proj p ∈ c.dom := by
      rw [hx]
      exact c.mem
    have hp := c.recover p inside
    rw [hx] at hp
    refine ⟨c.coord p • y,?_⟩
    apply Subtype.ext
    change Quotient.mk (orbit D Y) (c.sec s,c.coord p • y) =
      Quotient.mk (orbit D Y) (p,y)
    apply Quotient.sound
    exact ⟨c.coord p,hp,rfl⟩

def trivialize (s : S.carrier) (c : Frame D s) : Y.carrier ≃ Fiber D Y s :=
  Equiv.ofBijective (sectionPoint D Y s c) (sectionPoint_bijective D Y s c)

def translated (s : S.carrier) (c : Frame D s) (g : G.carrier)
    (y : Y.carrier) : Fiber D Y s :=
  ⟨q D Y (D.right (c.sec s) g) y,(D.over _ _).trans (c.over s c.mem)⟩

/-- The quotient map in a principal product chart sends [(s,g),y]
to the fiber coordinate g • y. -/
theorem translated_coord (s : S.carrier) (c : Frame D s) (g : G.carrier)
    (y : Y.carrier) :
    (trivialize D Y s c).symm (translated D Y s c g y) = g • y := by
  have he : translated D Y s c g y = trivialize D Y s c (g • y) := by
    symm
    apply Subtype.ext
    change Quotient.mk (orbit D Y) (c.sec s,g • y) =
      Quotient.mk (orbit D Y) (D.right (c.sec s) g,y)
    apply Quotient.sound
    exact ⟨g,rfl,rfl⟩
  rw [he,Equiv.symm_apply_apply]

def fiberQ (s : S.carrier) (c : Frame D s) (y : Y.carrier)
    (p : G.model × Y.model) : Y.model :=
  encode Y y ((trivialize D Y s c).symm
    (translated D Y s c (decode G 1 p.1) (decode Y y p.2)))

theorem fiberQ_eq (s : S.carrier) (c : Frame D s) (y : Y.carrier) :
    fiberQ D Y s c y = localAction G Y y := by
  funext p
  unfold fiberQ localAction
  rw [translated_coord]

/-- The full coordinate expression for q, including the base variable. -/
def quotientCoordinates (s : S.carrier) (c : Frame D s) (y : Y.carrier) :
    S.model × (G.model × Y.model) → S.model × Y.model :=
  fun p => (p.1,fiberQ D Y s c y p.2)

/-- Verify this expression against the actual orbit quotient throughout
the domain of the chosen principal product chart. -/
theorem quotientCoordinates_spec (s : S.carrier) (c : Frame D s) (y : Y.carrier)
    (b : S.model) (hb : b ∈ centeredTarget S s)
    (ht : decode S s b ∈ c.dom) (g : G.model) (z : Y.model) :
    let t := decode S s b
    let d := atBase D s c t ht
    let x := translated D Y t d (decode G 1 g) (decode Y y z)
    quotientCoordinates D Y s c y (b,g,z) =
      (encode S s (f D Y x.val),encode Y y ((trivialize D Y t d).symm x)) := by
  intro t d x
  have he : encode S s t = b := encode_decode S hb
  rw [x.property,he]
  change (b,fiberQ D Y s c y (g,z)) = (b,fiberQ D Y t d y (g,z))
  rw [fiberQ_eq D Y s c y,fiberQ_eq D Y t d y]

variable [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model]

/-- Apply the real differential of q to the principal horizontal
velocity and zero velocity in Y. -/
def realLift (A : PrincipalConnection D) (s : S.carrier) (c : Frame D s)
    (y : Y.carrier) (v : S.model) (x : Fiber D Y s) : S.model × Y.model :=
  fderiv ℝ (quotientCoordinates D Y s c y)
    ((0 : S.model),(0 : G.model),encode Y y ((trivialize D Y s c).symm x))
    (v,(horizontalPart D A s c v).val,(0 : Y.model))

/-- The horizontal lift calculation for an arbitrary real base velocity.
Specializing to v and i v gives the two real coordinate directions in
the proof of Lemma 2.30. -/
theorem realLift_value (A : PrincipalConnection D) (h : HolomorphicAction G Y)
    (s : S.carrier) (c : Frame D s) (y : Y.carrier) (v : S.model)
    (z : Y.model) (hz : z ∈ centeredTarget Y y) :
    realLift D Y A s c y v (trivialize D Y s c (decode Y y z)) =
      (v,tau (localAction G Y y) z (sectionForm D A s c v)) := by
  have hd : DifferentiableAt ℂ (localAction G Y y) ((0 : G.model),z) :=
    (actionNear G Y h y z hz).self_of_nhds
  have hr : HasFDerivAt (fiberQ D Y s c y)
      ((fderiv ℂ (localAction G Y y) ((0 : G.model),z)).restrictScalars ℝ)
      ((0 : G.model),z) := by
    rw [fiberQ_eq D Y s c y]
    exact hd.hasFDerivAt.restrictScalars ℝ
  unfold realLift quotientCoordinates
  rw [Equiv.symm_apply_apply,encode_decode Y hz,productDerivative hr v]
  change (v,fderiv ℂ (localAction G Y y) (0,z) (-sectionForm D A s c v,0)) = _
  rw [horizontalSign]

/-- Coordinate descriptions on the actual fibers of f. The second pair
is stored in the unconjugated model, so conjugation swaps the pairs. -/
abbrev Lifts :=
  (s : S.carrier) → Frame D s → Y.carrier → S.model → Fiber D Y s →
    (S.model × Y.model) × (S.model × Y.model)

/-- The (1,0) component of the complexified real horizontal lift. -/
def induced10 (A : PrincipalConnection D) : Lifts D Y :=
  fun s c y v x =>
    let a := realLift D Y A s c y v x
    let b := realLift D Y A s c y (Complex.I • v) x
    ((coeff10 a.1 b.1,coeff10 a.2 b.2),
     (coeff01 a.1 b.1,coeff01 a.2 b.2))

/-- The conjugate (0,1) component of the same real connection. -/
def induced01 (A : PrincipalConnection D) : Lifts D Y :=
  fun s c y v x =>
    ((induced10 D Y A s c y v x).2,(induced10 D Y A s c y v x).1)

def inChart (n : Lifts D Y) (s : S.carrier) (c : Frame D s)
    (y : Y.carrier) (v : S.model) (z : Y.model) :=
  n s c y v (trivialize D Y s c (decode Y y z))

/-- The local formula of Lemma 2.30. For a coordinate basis vector v,
the two coefficients of the section form are Aᵢ and Bᵢ-bar. Complex
linearity of the infinitesimal action gives the two vertical fields. -/
theorem localExpansion (A : PrincipalConnection D) (h : HolomorphicAction G Y)
    (s : S.carrier) (c : Frame D s) (y : Y.carrier) (v : S.model)
    (z : Y.model) (hz : z ∈ centeredTarget Y y) :
    inChart D Y (induced10 D Y A) s c y v z =
      ((v,tau (localAction G Y y) z
        (coeff10 (sectionForm D A s c v) (sectionForm D A s c (Complex.I • v)))),
       (0,tau (localAction G Y y) z
        (coeff01 (sectionForm D A s c v) (sectionForm D A s c (Complex.I • v))))) := by
  simp only [inChart,induced10,
    realLift_value D Y A h s c y v z hz,
    realLift_value D Y A h s c y (Complex.I • v) z hz,
    coeff10_base,coeff01_base,coeff10_map,coeff01_map]

/-- The local formula for the conjugate lift exchanges the two
Wirtinger coefficients and conjugates the stored tangent components. -/
theorem localExpansion01 (A : PrincipalConnection D) (h : HolomorphicAction G Y)
    (s : S.carrier) (c : Frame D s) (y : Y.carrier) (v : S.model)
    (z : Y.model) (hz : z ∈ centeredTarget Y y) :
    inChart D Y (induced01 D Y A) s c y v z =
      ((0,tau (localAction G Y y) z
        (coeff01 (sectionForm D A s c v) (sectionForm D A s c (Complex.I • v)))),
       (v,tau (localAction G Y y) z
        (coeff10 (sectionForm D A s c v) (sectionForm D A s c (Complex.I • v))))) := by
  change ((inChart D Y (induced10 D Y A) s c y v z).2,
    (inChart D Y (induced10 D Y A) s c y v z).1) = _
  rw [localExpansion D Y A h s c y v z hz]

/-- The product-coordinate relative holomorphy condition for a (1,0)
lift, in every smooth principal frame and every holomorphic fiber chart.
The second vertical coefficient represents an antiholomorphic field
after the conjugation in the complexified tangent space. -/
def RelativelyHolomorphic (n : Lifts D Y) : Prop :=
  ∀ (s : S.carrier) (c : Frame D s) (y : Y.carrier) (v : S.model) (z : Y.model),
    z ∈ centeredTarget Y y →
    (inChart D Y n s c y v z).1.1 = v ∧
    (inChart D Y n s c y v z).2.1 = 0 ∧
    DifferentiableAt ℂ (fun w => (inChart D Y n s c y v w).1.2) z ∧
    DifferentiableAt ℂ (fun w => (inChart D Y n s c y v w).2.2) z

/-- The mixed relative holomorphy condition for the (0,1) lift. -/
def MixedRelativelyHolomorphic (n : Lifts D Y) : Prop :=
  ∀ (s : S.carrier) (c : Frame D s) (y : Y.carrier) (v : S.model) (z : Y.model),
    z ∈ centeredTarget Y y →
    (inChart D Y n s c y v z).1.1 = 0 ∧
    (inChart D Y n s c y v z).2.1 = v ∧
    DifferentiableAt ℂ (fun w => (inChart D Y n s c y v w).1.2) z ∧
    DifferentiableAt ℂ (fun w => (inChart D Y n s c y v w).2.2) z

/-- Lemma 2.30, both conclusions. This supplies the relative holomorphy
step for the subsequent parent lemma lem:affine_map_associated.
Its kernel computation and the passage to the effective principal
bundle remain separate geometric arguments. -/
theorem lemma230 (h : HolomorphicAction G Y) (A : PrincipalConnection D) :
    RelativelyHolomorphic D Y (induced10 D Y A) ∧
    MixedRelativelyHolomorphic D Y (induced01 D Y A) := by
  have h10 : RelativelyHolomorphic D Y (induced10 D Y A) := by
    intro s c y v z hz
    have hd (a : G.model) :
        DifferentiableAt ℂ (fun w => tau (localAction G Y y) w a) z :=
      tauRegular (localAction G Y y) a z (actionNear G Y h y z hz)
    let a := sectionForm D A s c v
    let b := sectionForm D A s c (Complex.I • v)
    have nh := (centeredTarget_open Y y).mem_nhds hz
    have e10 : (fun w => (inChart D Y (induced10 D Y A) s c y v w).1.2) =ᶠ[𝓝 z]
        fun w => tau (localAction G Y y) w (coeff10 a b) := by
      filter_upwards [nh] with w hw
      simp only [localExpansion D Y A h s c y v w hw,a,b]
    have e01 : (fun w => (inChart D Y (induced10 D Y A) s c y v w).2.2) =ᶠ[𝓝 z]
        fun w => tau (localAction G Y y) w (coeff01 a b) := by
      filter_upwards [nh] with w hw
      simp only [localExpansion D Y A h s c y v w hw,a,b]
    refine ⟨?_,?_,
      ((hd (coeff10 a b)).hasFDerivAt.congr_of_eventuallyEq e10).differentiableAt,
      ((hd (coeff01 a b)).hasFDerivAt.congr_of_eventuallyEq e01).differentiableAt⟩
    · rw [localExpansion D Y A h s c y v z hz]
    · rw [localExpansion D Y A h s c y v z hz]
  refine ⟨h10,?_⟩
  intro s c y v z hz
  obtain ⟨p10,p01,d10,d01⟩ := h10 s c y v z hz
  exact ⟨p01,p10,d01,d10⟩

end NzLean.ComplexGeometry.AssociatedBundle

end
