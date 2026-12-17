import ComplexFiberBundle.Geometry.HolomorphicConnections.InducedPureConnection
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel

noncomputable section

open Filter
open NzLean.DifferentialGeometry.Bundle214
open scoped Manifold ContDiff Topology

namespace NzLean.ComplexGeometry.AffineRH218

/- Li–Sheng, arXiv:2602.13838v3, §2, Lemma 2.18 (lem:RH_space),
line 671, and the preceding definitions def: cpx fiber bundle and
def:dbar_operator. The parent application is cor:RH_LC_space.
Varying the Dolbeault operator and establishing the nonemptiness
criterion in that corollary remain separate steps.

We use the differentiable-family description of a complex fiber bundle
immediately following def: cpx fiber bundle. The imported domain from
Lemma 2.14 has real smooth bundle trivializations and an adapted atlas
for the integrable vertical complex structure. The following lemmas
expose these data and the differential and complexification conventions
used in the coordinate tests below. In particular, the smooth product
trivializations need not be holomorphic on the fibers. -/

universe v

/-- The imported complexification represents (u + i w)/2 by the pair
(u,w). These identities check its scalar action, conjugation, the two
base inclusions and the normalization of coordinate evaluation. -/
lemma complexificationRules {E F : Type v}
    [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [Module ℂ F]
    (L : E →ₗ[ℝ] F) (u w : E) (a : ℂ) (b : F) :
    (∀ z : CVec E, z = vec (vr z) (vi z)) ∧
    a • vec u w = vec (a.re • u - a.im • w) (a.re • w + a.im • u) ∧
    barV (vec u w) = vec u (-w) ∧
    cMap L (vec u w) = vec (L u) (L w) ∧
    incl10 b = vec b (-(Complex.I • b)) ∧
    incl01 b = vec b (Complex.I • b) ∧
    readCoord L (vec u w) = (2 : ℂ)⁻¹ • (L u + Complex.I • L w) := by
  refine ⟨?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
  intro z
  apply vec_ext <;> rfl

private lemma sameClass {E : Type*} [AddCommGroup E] [Module ℂ E]
    (W : Submodule ℂ E) (u v : E) :
    W.mkQ u = W.mkQ v ↔ u - v ∈ W := by
  rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ]

private lemma barZero {E : Type*} [AddCommGroup E] [Module ℝ E] :
    barV (0 : CVec E) = 0 := by
  simpa only [sub_self] using barV_sub (0 : CVec E) 0

private lemma readPlus {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [Module ℂ F]
    (L : E →ₗ[ℝ] F) (u v : CVec E) :
    readCoord L (u + v) = readCoord L u + readCoord L v := by
  simp only [readCoord, vr_add, vi_add, map_add, smul_add]
  abel

private lemma readMinus {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [Module ℂ F]
    (L : E →ₗ[ℝ] F) (u v : CVec E) :
    readCoord L (u - v) = readCoord L u - readCoord L v := by
  apply eq_sub_iff_add_eq.mpr
  rw [← readPlus, sub_add_cancel]

variable {B V : Type v}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (B × V) X]
  {S : Type*} [TopologicalSpace S] [ChartedSpace B S]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace V Y]
  {f : X → S}
  (G : ComplexFiberBundle (B := B) (V := V) (Y := Y) f)
  [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
  [IsManifold 𝓘(ℝ, B × V) ∞ X] [IsManifold 𝓘(ℂ, B) ∞ S]
  [IsScalarTower ℝ ℂ B] [IsScalarTower ℝ ℂ V]
  [SMulCommClass ℝ ℂ B] [SMulCommClass ℝ ℂ V]

/-- The underlying smooth bundle in the paper's definition. The source
of each real trivialization is the whole inverse image of an open base
neighborhood, and its target contains the entire fixed typical fiber Y.
Both directions are smooth in the product charts of S and Y. -/
lemma smoothBundleData
    (H : ComplexFiberBundle (B := B) (V := V) (Y := Y) f) :
    ContMDiff 𝓘(ℝ, B × V) 𝓘(ℝ, B) ∞ f ∧
    IsManifold 𝓘(ℝ, V) ∞ Y ∧ Nonempty Y ∧
    ∀ s : S, ∃ (U : Set S) (e : OpenPartialHomeomorph X (S × Y)),
      s ∈ U ∧ IsOpen U ∧ e.source = f ⁻¹' U ∧
      e.target = U ×ˢ (Set.univ : Set Y) ∧
      (∀ x ∈ e.source, (e x).1 = f x) ∧
      (∀ (t : S) (y : Y),
        ContMDiffOn 𝓘(ℝ, B × V) 𝓘(ℝ, B × V) ∞
          (fun x : X => ((chartAt B t) ((e x).1), (chartAt V y) ((e x).2)))
          {x : X | x ∈ e.source ∧ (e x).1 ∈ (chartAt B t).source ∧
            (e x).2 ∈ (chartAt V y).source}) ∧
      ∀ (t : S) (y : Y),
        ContMDiffOn 𝓘(ℝ, B × V) 𝓘(ℝ, B × V) ∞
          (fun w : B × V => e.symm ((chartAt B t).symm w.1, (chartAt V y).symm w.2))
          {w : B × V | w.1 ∈ (chartAt B t).target ∧ w.2 ∈ (chartAt V y).target ∧
            ((chartAt B t).symm w.1, (chartAt V y).symm w.2) ∈ e.target} := by
  refine ⟨H.smooth, H.fiber_manifold, H.fiber_nonempty, ?_⟩
  intro s
  obtain ⟨U,e,hs,h⟩ := H.trivializations s
  exact ⟨U,e,hs,h.open_base,h.source_eq,h.target_eq,h.over_base,
    h.forward_smooth,h.inverse_smooth⟩

/-- Relative integrability is expressed by an adapted coordinate cover.
The chart and its inverse are real smooth. The base chart and its
inverse are holomorphic, and the vertical differential intertwines J
with multiplication by i. These are precisely the chart conditions
used to read the two vertical blocks of a connection. -/
lemma adaptedAtlas :
    (∀ (x : X) (k : (proj G x).ker), G.J x (G.J x k) = -k) ∧
    (∀ x : X, ∃ c : Coord G, x ∈ c.total.source) ∧
    ∀ c : Coord G,
      ContMDiffOn 𝓘(ℝ, B × V) 𝓘(ℝ, B × V) ∞ c.total c.total.source ∧
      ContMDiffOn 𝓘(ℝ, B × V) 𝓘(ℝ, B × V) ∞ c.total.symm c.total.target ∧
      ContMDiffOn 𝓘(ℂ, B) 𝓘(ℂ, B) ∞ c.base c.base.source ∧
      ContMDiffOn 𝓘(ℂ, B) 𝓘(ℂ, B) ∞ c.base.symm c.base.target ∧
      (∀ y ∈ c.base.source, Function.Bijective (baseD c.base y)) ∧
      (∀ x ∈ c.total.source, f x ∈ c.base.source) ∧
      (∀ x ∈ c.total.source, (c.total x).1 = c.base (f x)) ∧
      ∀ x ∈ c.total.source, ∀ k : (proj G x).ker,
        fiberD c.total x (G.J x k).val = Complex.I • fiberD c.total x k.val :=
  ⟨G.square,G.cover,fun c =>
    ⟨c.total_smooth,c.total_inverse,c.base_holomorphic,c.base_inverse,
      c.base_regular,c.lies_over,c.projection,c.fiber_holomorphic⟩⟩

/-- The projection and the vertical-coordinate differential are actual
real manifold derivatives. -/
lemma chartDifferentials (c : Coord G) (x : X) (w : RealT B V x) :
    proj G x w = mfderiv 𝓘(ℝ, B × V) 𝓘(ℝ, B) f x w ∧
    fiberD c.total x w =
      mfderiv 𝓘(ℝ, B × V) 𝓘(ℝ, V) (fun y : X => (c.total y).2) x w :=
  ⟨rfl,rfl⟩

/-- The imported base frame is the linear equivalence obtained from
the complex manifold derivative of the holomorphic base coordinate.
The last two identities identify its inverse on both sides. -/
lemma baseJacobian (c : Coord G) (x : X) (hx : x ∈ c.total.source) :
    baseD c.base (f x) =
      (mfderiv 𝓘(ℂ, B) 𝓘(ℂ, B) c.base (f x)).toLinearMap ∧
    (∀ b : B, baseFrame G c x hx b =
      LinearEquiv.ofBijective (baseD c.base (f x))
        (c.base_regular (f x) (c.lies_over x hx)) b) ∧
    (∀ u : B, baseD c.base (f x) ((baseFrame G c x hx).symm u) = u) ∧
    ∀ b : B, (baseFrame G c x hx).symm (baseD c.base (f x) b) = b :=
  ⟨rfl,fun _ => rfl,fun u => (baseFrame G c x hx).apply_symm_apply u,
    fun b => (baseFrame G c x hx).symm_apply_apply b⟩

/-- Every argument of a coordinate coefficient function comes from an
actual tangent vector over a point of the chart. Thus the regularity
tests below prescribe the coefficient on the entire chart domain. -/
lemma chartArguments (c : Coord G) (w : (B × V) × B)
    (hw : w ∈ c.total.target ×ˢ (Set.univ : Set B)) :
    ∃ x ∈ c.total.source, ∃ b : B, (c.total x, baseD c.base (f x) b) = w := by
  let x := c.total.symm w.1
  have hx : x ∈ c.total.source := c.total.map_target hw.1
  refine ⟨x,hx,(baseFrame G c x hx).symm w.2,?_⟩
  exact Prod.ext (c.total.right_inv hw.1) ((baseJacobian G c x hx).2.2.1 w.2)

/-- In the real pair presentation, the vertical (0,1) and (1,0)
subspaces consist respectively of (k,Jk) and (k,−Jk), with df(k)=0.
This identifies the quotient in InducedAC_eq and the vertical tangent
which occurs in the coefficient sheaf f_* T_{X/S}. -/
lemma verticalTypes (x : X) (z : CVec (RealT B V x)) :
    (z ∈ vertical01 G x ↔
      ∃ k : (proj G x).ker, z = vec k.val (G.J x k).val) ∧
    (barV z ∈ vertical01 G x ↔
      ∃ k : (proj G x).ker, z = vec k.val (-(G.J x k).val)) := by
  have ha (w : CVec (RealT B V x)) : w ∈ vertical01 G x ↔
      ∃ k : (proj G x).ker, w = vec k.val (G.J x k).val := by
    constructor
    · intro hw
      obtain ⟨k,hk⟩ :=
        (mem_antiVertical (proj G x) (G.J x) (G.square x) w).mp hw
      subst w
      exact ⟨k,rfl⟩
    · rintro ⟨k,rfl⟩
      exact (mem_antiVertical (proj G x) (G.J x) (G.square x) _).mpr ⟨k,rfl⟩
  refine ⟨ha z,?_⟩
  constructor
  · intro h
    obtain ⟨k,hk⟩ := (ha (barV z)).mp h
    exact ⟨k,(barV_barV z).symm.trans (congrArg barV hk)⟩
  · rintro ⟨k,rfl⟩
    exact (ha _).mpr ⟨k,barV_barV (vec k.val (G.J x k).val)⟩

lemma conjugateProjection (x : X) (b : B) (z : CVec (RealT B V x)) :
    cMap (proj G x) z = incl01 b ↔
      cMap (proj G x) (barV z) = incl10 b := by
  constructor
  · intro h
    exact (cMap_barV (proj G x) z).trans (congrArg barV h)
  · intro h
    calc
      cMap (proj G x) z = cMap (proj G x) (barV (barV z)) :=
        congrArg (cMap (proj G x)) (barV_barV z).symm
      _ = barV (incl10 b) :=
        (cMap_barV (proj G x) (barV z)).trans (congrArg barV h)
      _ = incl01 b := barV_barV (incl01 b)

/-- The complexified tangent modulo the vertical antiholomorphic tangent. -/
abbrev QuotT (x : X) := CVec (RealT B V x) ⧸ vertical01 G x

abbrev AlmostField := (x : X) → B →ₗ[ℂ] QuotT G x

/-- Evaluation of a complex-linear map on the conjugate base tangent
is conjugate-linear in the original base vector. -/
abbrev DbarField := (x : X) → B →ₛₗ[starRingEnd ℂ] QuotT G x

/-- The quotient map of InducedAC_eq on ambient homomorphisms. -/
def induce : Lift10 G →ₗ[ℂ] AlmostField G where
  toFun p x := (vertical01 G x).mkQ.comp (p x)
  map_add' := by
    intro p q
    funext x
    apply LinearMap.ext
    intro b
    exact map_add (vertical01 G x).mkQ (p x b) (q x b)
  map_smul' := by
    intro a p
    funext x
    apply LinearMap.ext
    intro b
    exact map_smul (vertical01 G x).mkQ a (p x b)

/-- Holomorphic dependence on the fiber variable for every fixed base
coordinate and every input in the base coordinate frame. -/
def FiberHolomorphic (U : Set (B × V)) (g : (B × V) × B → V) : Prop :=
  ∀ s b : B, DifferentiableOn ℂ (fun z : V => g ((s,z),b))
    {z : V | (s,z) ∈ U}

/-- Smooth, relatively holomorphic unbarred vertical coefficients in
every adapted chart. The base argument is the Jacobian ds(b). -/
def RelHol (p : Lift10 G) : Prop :=
  ∀ c : Coord G, ∃ g : (B × V) × B → V,
    ContDiffOn ℝ ∞ g (c.total.target ×ˢ Set.univ) ∧
    FiberHolomorphic c.total.target g ∧
    ∀ x ∈ c.total.source, ∀ b : B,
      readCoord (fiberD c.total x) (p x b) =
        g (c.total x, baseD c.base (f x) b)

/-- The invariant input b and the base coordinate input u=ds(b)
give equivalent tests for quotient coefficients. This applies to both
linear almost connections and conjugate-linear Dolbeault fields. -/
lemma quotientFrame_iff (c : Coord G)
    (a : (x : X) → B → QuotT G x) (g : (B × V) × B → V) :
    (∀ x ∈ c.total.source, ∀ b : B, ∀ z : CVec (RealT B V x),
      (vertical01 G x).mkQ z = a x b →
      readCoord (fiberD c.total x) z = g (c.total x, baseD c.base (f x) b)) ↔
    ∀ (x : X) (hx : x ∈ c.total.source) (u : B) (z : CVec (RealT B V x)),
      (vertical01 G x).mkQ z = a x ((baseFrame G c x hx).symm u) →
      readCoord (fiberD c.total x) z = g (c.total x,u) := by
  constructor
  · intro h x hx u z hz
    exact (h x hx ((baseFrame G c x hx).symm u) z hz).trans
      (congrArg (fun b : B => g (c.total x,b))
        ((baseJacobian G c x hx).2.2.1 u))
  · intro h x hx b z hz
    have he := h x hx (baseD c.base (f x) b) z
    rw [(baseJacobian G c x hx).2.2.2 b] at he
    exact he hz

/-- Definition def:dbar_operator. The quotient splitting projects to
the antiholomorphic inclusion of the base tangent. Its vertical
coefficient is real smooth in adapted coordinates. There is no
integrability or lifting condition on this fixed operator. -/
def IsDbar (d : DbarField G) : Prop :=
  (∀ x : X, ∀ b : B, ∃ z : CVec (RealT B V x),
    cMap (proj G x) z = incl01 b ∧
      (vertical01 G x).mkQ z = d x b) ∧
  ∀ c : Coord G, ∃ g : (B × V) × B → V,
    ContDiffOn ℝ ∞ g (c.total.target ×ˢ Set.univ) ∧
    ∀ (x : X) (hx : x ∈ c.total.source) (u : B) (z : CVec (RealT B V x)),
      (vertical01 G x).mkQ z = d x ((baseFrame G c x hx).symm u) →
      readCoord (fiberD c.total x) z = g (c.total x,u)

/-- Almost connections satisfying the lifting condition. The quotient
splitting has smooth, fiberwise holomorphic unbarred coefficients.
The equivalence with existence of a genuine relatively holomorphic
lift is proved in liftingCriterion below. -/
def IsLC (a : AlmostField G) : Prop :=
  (∀ x : X, ∀ b : B, ∃ z : CVec (RealT B V x),
    cMap (proj G x) z = incl10 b ∧
      (vertical01 G x).mkQ z = a x b) ∧
  ∀ c : Coord G, ∃ g : (B × V) × B → V,
    ContDiffOn ℝ ∞ g (c.total.target ×ˢ Set.univ) ∧
    FiberHolomorphic c.total.target g ∧
    ∀ (x : X) (hx : x ∈ c.total.source) (u : B) (z : CVec (RealT B V x)),
      (vertical01 G x).mkQ z = a x ((baseFrame G c x hx).symm u) →
      readCoord (fiberD c.total x) z = g (c.total x,u)

/-- Purity prescribes the quotient induced by the conjugate lift.
IsLift10 includes the splitting equation and smoothness of both blocks. -/
def IsPureRH (d : DbarField G) (p : Lift10 G) : Prop :=
  IsLift10 G p ∧ RelHol G p ∧
  ∀ x : X, ∀ b : B, (vertical01 G x).mkQ (barV (p x b)) = d x b

abbrev RH (d : DbarField G) := {p : Lift10 G // IsPureRH G d p}
abbrev LC := {a : AlmostField G // IsLC G a}

/- Differentiating the inverse total chart with the first coordinate
fixed constructs a vertical velocity with prescribed fiber coordinate. -/
private lemma verticalVelocity (c : Coord G) (x : X) (hx : x ∈ c.total.source)
    (v : V) : ∃ w : RealT B V x,
      proj G x w = 0 ∧ fiberD c.total x w = v := by
  let z₀ : V := (c.total x).2
  let a : V → B × V := fun z => ((c.total x).1, z)
  let γ : V → X := c.total.symm ∘ a
  let q : X → V := fun y => (c.total y).2
  have ha₀ : a z₀ ∈ c.total.target := c.total.map_source hx
  have hγx : γ z₀ = x := c.total.left_inv hx
  have ha : DifferentiableAt ℝ a z₀ := by
    have hc : DifferentiableAt ℝ (fun _ : V => (c.total x).1) z₀ := by
      apply differentiableAt_const
    have hi : DifferentiableAt ℝ (id : V → V) z₀ := by
      apply differentiableAt_id
    exact hc.prodMk hi
  have hγ : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, B × V) γ z₀ :=
    ((c.total_inverse.contMDiffAt
      (c.total.open_target.mem_nhds ha₀)).mdifferentiableAt (by simp)).comp
        z₀ (mdifferentiableAt_iff_differentiableAt.mpr ha)
  have hq : MDifferentiableAt 𝓘(ℝ, B × V) 𝓘(ℝ, V) q (γ z₀) := by
    rw [hγx]
    have hs : MDifferentiableAt 𝓘(ℝ, B × V) 𝓘(ℝ, V)
        (fun p : B × V => p.2) (c.total x) := by
      rw [mdifferentiableAt_iff_differentiableAt]
      apply differentiableAt_snd
    exact hs.comp x ((c.total_smooth.contMDiffAt
      (c.total.open_source.mem_nhds hx)).mdifferentiableAt (by simp))
  have ht : ∀ᶠ z in 𝓝 z₀, a z ∈ c.total.target :=
    ha.continuousAt (c.total.open_target.mem_nhds ha₀)
  have inChart (z : V) (hz : a z ∈ c.total.target) :
      (c.total (γ z)).1 = (c.total x).1 ∧ (c.total (γ z)).2 = z := by
    have he : c.total (γ z) = a z := c.total.right_inv hz
    rw [he]
    exact ⟨rfl, rfl⟩
  have heF : (f ∘ γ) =ᶠ[𝓝 z₀] (fun _ : V => f x) := by
    refine ht.mono ?_
    intro z hz
    have hm : γ z ∈ c.total.source := c.total.map_target hz
    have he := (inChart z hz).1
    rw [c.projection (γ z) hm, c.projection x hx] at he
    exact (c.base.left_inv (c.lies_over _ hm)).symm.trans
      ((congrArg c.base.symm he).trans (c.base.left_inv (c.lies_over _ hx)))
  have heQ : (q ∘ γ) =ᶠ[𝓝 z₀] (id : V → V) := by
    refine ht.mono ?_
    intro z hz
    exact (inChart z hz).2
  let w : RealT B V x := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, B × V) γ z₀ v
  refine ⟨w, ?_, ?_⟩
  · let A : X → B := fun y => mfderiv 𝓘(ℝ, B × V) 𝓘(ℝ, B) f y w
    refine (congrArg A hγx).symm.trans ?_
    by_cases hf : MDifferentiableAt 𝓘(ℝ, B × V) 𝓘(ℝ, B) f (γ z₀)
    · have H : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, B) (f ∘ γ) z₀ =
          mfderiv 𝓘(ℝ, V) 𝓘(ℝ, B) (fun _ : V => f x) z₀ := by
        apply Filter.EventuallyEq.mfderiv_eq
        exact heF
      rw [mfderiv_comp z₀ hf hγ, mfderiv_const] at H
      exact DFunLike.congr_fun H v
    · change mfderiv 𝓘(ℝ, B × V) 𝓘(ℝ, B) f (γ z₀) w = 0
      simp [mfderiv, hf] <;> rfl
  · let A : X → V := fun y => mfderiv 𝓘(ℝ, B × V) 𝓘(ℝ, V) q y w
    refine (congrArg A hγx).symm.trans ?_
    have H : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (q ∘ γ) z₀ =
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (id : V → V) z₀ := by
      apply Filter.EventuallyEq.mfderiv_eq
      exact heQ
    rw [mfderiv_comp z₀ hq hγ, mfderiv_id] at H
    exact DFunLike.congr_fun H v

/-- Restriction of the fiber coordinate differential to ker(df). -/
def chartVerticalD (c : Coord G) (x : X) :
    (proj G x).ker →ₗ[ℝ] V :=
  (fiberD c.total x).comp (proj G x).ker.subtype

/- The splitting supplied by d makes df onto. Together with the vertical
velocities this makes (df,dz) a surjective endomorphism of the
finite-dimensional real model B × V. Hence it is injective as well. -/
private lemma chartVerticalBijective (d : DbarField G) (hd : IsDbar G d)
    (c : Coord G) (x : X) (hx : x ∈ c.total.source) :
    Function.Bijective (chartVerticalD G c x) := by
  letI : FiniteDimensional ℝ B := Module.Finite.trans ℂ B
  letI : FiniteDimensional ℝ V := Module.Finite.trans ℂ V
  let P : (B × V) →ₗ[ℝ] (B × V) :=
    (proj G x).prod (fiberD c.total x)
  have hs : Function.Surjective P := by
    rintro ⟨b,y⟩
    obtain ⟨z,hz,_⟩ := hd.1 x b
    let r : RealT B V x := vr z
    have hr : proj G x r = b := congrArg vr hz
    obtain ⟨w,hw,hy⟩ := verticalVelocity G c x hx (y - fiberD c.total x r)
    refine ⟨r + w, ?_⟩
    change (proj G x (r + w), fiberD c.total x (r + w)) = (b,y)
    rw [map_add, map_add, hr, hw, hy, add_zero,
      add_comm (fiberD c.total x r), sub_add_cancel]
  rw [← LinearMap.injective_iff_surjective] at hs
  constructor
  · intro u v h
    have hu : proj G x u.val = 0 := u.property
    have hv : proj G x v.val = 0 := v.property
    change fiberD c.total x u.val = fiberD c.total x v.val at h
    have huv : P u.val = P v.val := by
      change (proj G x u.val, fiberD c.total x u.val) =
        (proj G x v.val, fiberD c.total x v.val)
      rw [hu, hv, h]
    exact Subtype.ext (hs huv)
  · intro y
    obtain ⟨w,hw,hy⟩ := verticalVelocity G c x hx y
    exact ⟨⟨w,hw⟩,hy⟩

/-- The real presentation of the vertical coordinate isomorphism. -/
def verticalFrame (d : DbarField G) (hd : IsDbar G d)
    (c : Coord G) (x : X) (hx : x ∈ c.total.source) :
    (proj G x).ker ≃ₗ[ℝ] V :=
  LinearEquiv.ofBijective (chartVerticalD G c x)
    (chartVerticalBijective G d hd c x hx)

lemma verticalFrame_J (d : DbarField G) (hd : IsDbar G d)
    (c : Coord G) (x : X) (hx : x ∈ c.total.source)
    (k : (proj G x).ker) :
    verticalFrame G d hd c x hx (G.J x k) =
      Complex.I • verticalFrame G d hd c x hx k :=
  c.fiber_holomorphic x hx k

private lemma antiChart (c : Coord G) (x : X) (hx : x ∈ c.total.source)
    (z : CVec (RealT B V x)) (hz : z ∈ vertical01 G x) :
    cMap (proj G x) z = 0 ∧
      cMap (fiberD c.total x) z = incl01 (fiberD c.total x (vr z)) := by
  obtain ⟨k,hk⟩ := (verticalTypes G x z).1.mp hz
  subst z
  constructor
  · have h₁ : proj G x k.val = 0 := k.property
    have h₂ : proj G x (G.J x k).val = 0 := (G.J x k).property
    change vec (proj G x k.val) (proj G x (G.J x k).val) = 0
    apply vec_ext <;> simp [h₁, h₂]
  · change vec (fiberD c.total x k.val) (fiberD c.total x (G.J x k).val) =
      vec (fiberD c.total x k.val) (Complex.I • fiberD c.total x k.val)
    rw [c.fiber_holomorphic x hx k]

private lemma verticalBase (x : X) (z : CVec (RealT B V x))
    (hz : barV z ∈ vertical01 G x) : cMap (proj G x) z = 0 := by
  obtain ⟨c,hx⟩ := G.cover x
  have h := (cMap_barV (proj G x) (barV z)).trans
    (congrArg barV (antiChart G c x hx (barV z) hz).1)
  rw [barV_barV, barZero] at h
  exact h

private lemma verticalRead (c : Coord G) (x : X) (hx : x ∈ c.total.source)
    (z : CVec (RealT B V x)) (hz : barV z ∈ vertical01 G x) :
    readCoord (fiberD c.total x) z = fiberD c.total x (vr z) := by
  have h := (read01 (fiberD c.total x)
    (antiChart G c x hx (barV z) hz).2).2
  rw [barV_barV] at h
  exact h

private lemma baseZero (x : X) (z : CVec (RealT B V x))
    (hz : cMap (proj G x) z = 0) :
    proj G x (vr z) = 0 ∧ proj G x (vi z) = 0 := by
  constructor
  · change vr (cMap (proj G x) z) = 0
    rw [hz]
    simp
  · change vi (cMap (proj G x) z) = 0
    rw [hz]
    simp

/-- On the complexified vertical tangent the kernel of the unbarred
coordinate is exactly the vertical (0,1) tangent. The converse uses
the inverse vertical Jacobian. -/
lemma chartKernel (d : DbarField G) (hd : IsDbar G d)
    (c : Coord G) (x : X) (hx : x ∈ c.total.source)
    (z : CVec (RealT B V x)) :
    z ∈ vertical01 G x ↔ cMap (proj G x) z = 0 ∧
      readCoord (fiberD c.total x) z = 0 := by
  constructor
  · intro hz
    have h := antiChart G c x hx z hz
    exact ⟨h.1, (read01 (fiberD c.total x) h.2).1⟩
  · rintro ⟨hp,hz⟩
    obtain ⟨hr,hi⟩ := baseZero G x z hp
    let k : (proj G x).ker := ⟨vr z,hr⟩
    let m : (proj G x).ker := ⟨vi z,hi⟩
    have hm : m = G.J x k := by
      apply (verticalFrame G d hd c x hx).injective
      change fiberD c.total x (vi z) = fiberD c.total x (G.J x k).val
      calc
        _ = Complex.I • fiberD c.total x (vr z) := by
          rw [recover_imaginary (fiberD c.total x) z, hz, zero_add, sub_zero]
        _ = _ := (c.fiber_holomorphic x hx k).symm
    have he : vi z = (G.J x k).val := congrArg Subtype.val hm
    apply (verticalTypes G x z).1.mpr
    refine ⟨k, ?_⟩
    apply vec_ext
    · rfl
    · exact he

/-- The projection and unbarred coordinate distinguish the classes
modulo the vertical antiholomorphic tangent. -/
lemma classCoordinates (d : DbarField G) (hd : IsDbar G d)
    (c : Coord G) (x : X) (hx : x ∈ c.total.source)
    (u v : CVec (RealT B V x)) :
    (vertical01 G x).mkQ u = (vertical01 G x).mkQ v ↔
      cMap (proj G x) u = cMap (proj G x) v ∧
      readCoord (fiberD c.total x) u = readCoord (fiberD c.total x) v := by
  rw [sameClass, chartKernel G d hd c x hx, map_sub, readMinus,
    sub_eq_zero, sub_eq_zero]

private lemma blocksExt (x : X) {u v : CVec (RealT B V x)}
    (h : (vertical01 G x).mkQ u = (vertical01 G x).mkQ v)
    (k : (vertical01 G x).mkQ (barV u) = (vertical01 G x).mkQ (barV v)) :
    u = v := by
  apply fits_unique (proj G x) (G.J x) (G.square x) (p := v) (q := barV v)
  · exact ⟨(sameClass (vertical01 G x) u v).mp h,
      (sameClass (vertical01 G x) (barV u) (barV v)).mp k⟩
  · exact ⟨(sameClass (vertical01 G x) v v).mp rfl,
      (sameClass (vertical01 G x) (barV v) (barV v)).mp rfl⟩

/-- Each coordinate vector has a unique vertical (1,0) representative.
Its real component is obtained by the inverse of verticalFrame. -/
lemma uniqueVerticalCoordinate (d : DbarField G) (hd : IsDbar G d)
    (c : Coord G) (x : X) (hx : x ∈ c.total.source) (y : V) :
    ∃! z : CVec (RealT B V x), barV z ∈ vertical01 G x ∧
      readCoord (fiberD c.total x) z = y := by
  let k := (verticalFrame G d hd c x hx).symm y
  let w := vec k.val (G.J x k).val
  have hw : w ∈ vertical01 G x := (verticalTypes G x w).1.mpr ⟨k,rfl⟩
  have hbw : barV (barV w) ∈ vertical01 G x := by
    simpa only [barV_barV] using hw
  have hy : readCoord (fiberD c.total x) (barV w) = y :=
    (read01 (fiberD c.total x) (antiChart G c x hx w hw).2).2.trans
      ((verticalFrame G d hd c x hx).apply_symm_apply y)
  refine ⟨barV w, ⟨hbw,hy⟩, ?_⟩
  rintro z ⟨hz,hzy⟩
  apply blocksExt G x
  · exact (classCoordinates G d hd c x hx z (barV w)).mpr
      ⟨(verticalBase G x z hz).trans (verticalBase G x (barV w) hbw).symm,
        hzy.trans hy.symm⟩
  · exact (sameClass (vertical01 G x) _ _).mpr
      ((vertical01 G x).sub_mem hz hbw)

/-- A lift has base coefficients b and zero. Both vertical blocks are
smooth, with the imported normalization checked in complexificationRules. -/
lemma liftReads (d : DbarField G) (p : RH G d) :
    (∀ x : X, ∀ b : B, readCoord (proj G x) (p.val x b) = b ∧
      readCoord (proj G x) (barV (p.val x b)) = 0) ∧
    SmoothBlock G (fun x b => p.val x b) ∧
    SmoothBlock G (fun x b => barV (p.val x b)) :=
  ⟨fun x b => read10 (proj G x) (p.property.1.1 x b), p.property.1.2⟩

lemma dbarReads (d : DbarField G) (hd : IsDbar G d)
    (x : X) (b : B) (z : CVec (RealT B V x))
    (hz : (vertical01 G x).mkQ z = d x b) :
    readCoord (proj G x) z = 0 ∧ readCoord (proj G x) (barV z) = b := by
  obtain ⟨c,hx⟩ := G.cover x
  obtain ⟨w,hw,hwq⟩ := hd.1 x b
  have h := ((classCoordinates G d hd c x hx z w).mp (hz.trans hwq.symm)).1
  exact read01 (proj G x) (h.trans hw)

private lemma holAdd (p q : Lift10 G) (hp : RelHol G p) (hq : RelHol G q) :
    RelHol G (p + q) := by
  intro c
  obtain ⟨g,hg,hgf,eg⟩ := hp c
  obtain ⟨h,hh,hhf,eh⟩ := hq c
  refine ⟨fun t => g t + h t, hg.add hh, ?_, ?_⟩
  · intro s b
    exact (hgf s b).add (hhf s b)
  · intro x hx b
    change readCoord (fiberD c.total x) (p x b + q x b) = _
    rw [readPlus, eg x hx b, eh x hx b]

private lemma holSub (p q : Lift10 G) (hp : RelHol G p) (hq : RelHol G q) :
    RelHol G (p - q) := by
  intro c
  obtain ⟨g,hg,hgf,eg⟩ := hp c
  obtain ⟨h,hh,hhf,eh⟩ := hq c
  refine ⟨fun t => g t - h t, hg.sub hh, ?_, ?_⟩
  · intro s b
    exact (hgf s b).sub (hhf s b)
  · intro x hx b
    change readCoord (fiberD c.total x) (p x b - q x b) = _
    rw [readMinus, eg x hx b, eh x hx b]

private lemma holSmul (a : ℂ) (p : Lift10 G) (hp : RelHol G p) :
    RelHol G (a • p) := by
  intro c
  obtain ⟨g,hg,hf,he⟩ := hp c
  let L : ((B × V) × B) →L[ℝ] ((B × V) × B) :=
    (ContinuousLinearMap.fst ℝ (B × V) B).prod
      (a • ContinuousLinearMap.snd ℝ (B × V) B)
  refine ⟨fun t => g (t.1, a • t.2), ?_, ?_, ?_⟩
  · have hl : ContDiff ℝ ∞ (fun t : (B × V) × B => (t.1, a • t.2)) :=
      L.contDiff
    refine hg.comp hl.contDiffOn ?_
    intro t ht
    exact ⟨ht.1, Set.mem_univ _⟩
  · intro s b
    exact hf s (a • b)
  · intro x hx b
    change readCoord (fiberD c.total x) (a • p x b) =
      g (c.total x, a • baseD c.base (f x) b)
    simpa only [map_smul] using he x hx (a • b)

/-- Global complex-linear homomorphisms from the pulled back base
tangent to the vertical (1,0) tangent, smooth and holomorphic on each
fiber. Conjugation tests the vertical (1,0) condition. -/
def IsRelativeForm (t : Lift10 G) : Prop :=
  (∀ x : X, ∀ b : B, cMap (proj G x) (t x b) = 0) ∧
  (∀ x : X, ∀ b : B, barV (t x b) ∈ vertical01 G x) ∧
  RelHol G t

/-- The complex vector space A^{1,0}(S,f_* T_{X/S}). In def: cpx
fiber bundle the sections of f_* T_{X/S} over U are smooth vertical
sections on the full inverse image of U which are fiberwise holomorphic. -/
def relativeForms : Submodule ℂ (Lift10 G) where
  carrier := {t | IsRelativeForm G t}
  zero_mem' := by
    change IsRelativeForm G (0 : Lift10 G)
    refine ⟨?_, ?_, ?_⟩
    · intro x b
      exact map_zero (cMap (proj G x))
    · intro x b
      change barV (0 : CVec (RealT B V x)) ∈ vertical01 G x
      rw [barZero]
      exact (vertical01 G x).zero_mem
    · intro c
      refine ⟨fun _ => 0, ?_, ?_, ?_⟩
      · apply contDiffOn_const
      · intro s b
        apply differentiableOn_const
      · intro x hx b
        change readCoord (fiberD c.total x) (0 : CVec (RealT B V x)) = 0
        simpa only [sub_self] using
          readMinus (fiberD c.total x) (0 : CVec (RealT B V x)) 0
  add_mem' := by
    intro p q hp hq
    change IsRelativeForm G p at hp
    change IsRelativeForm G q at hq
    change IsRelativeForm G (p + q)
    refine ⟨?_, ?_, holAdd G p q hp.2.2 hq.2.2⟩
    · intro x b
      change cMap (proj G x) (p x b + q x b) = 0
      rw [map_add, hp.1 x b, hq.1 x b, add_zero]
    · intro x b
      change barV (p x b + q x b) ∈ vertical01 G x
      rw [barV_add]
      exact (vertical01 G x).add_mem (hp.2.1 x b) (hq.2.1 x b)
  smul_mem' := by
    intro a p hp
    change IsRelativeForm G p at hp
    change IsRelativeForm G (a • p)
    refine ⟨?_, ?_, holSmul G a p hp.2.2⟩
    · intro x b
      change cMap (proj G x) (a • p x b) = 0
      rw [map_smul, hp.1 x b, smul_zero]
    · intro x b
      change barV (a • p x b) ∈ vertical01 G x
      rw [barV_smul]
      exact (vertical01 G x).smul_mem _ (hp.2.1 x b)

/-- An intrinsic form is equivalently a field with values (k,−Jk)
for actual vertical tangent vectors k, whose vertical Jacobian
coefficients in the inverse base frame are smooth and fiberwise
holomorphic. This characterization is independent of the choice of d. -/
lemma sectionCriterion (t : Lift10 G) :
    t ∈ relativeForms G ↔
      (∀ x : X, ∀ b : B, ∃ k : (proj G x).ker,
        t x b = vec k.val (-(G.J x k).val)) ∧
      ∀ c : Coord G, ∃ g : (B × V) × B → V,
        ContDiffOn ℝ ∞ g (c.total.target ×ˢ Set.univ) ∧
        FiberHolomorphic c.total.target g ∧
        ∀ (x : X) (hx : x ∈ c.total.source) (u : B),
          fiberD c.total x (vr (t x ((baseFrame G c x hx).symm u))) =
            g (c.total x,u) := by
  change IsRelativeForm G t ↔ _
  constructor
  · rintro ⟨_,hb,hh⟩
    refine ⟨fun x b => (verticalTypes G x (t x b)).2.mp (hb x b),?_⟩
    intro c
    obtain ⟨g,hg,hf,he⟩ := hh c
    refine ⟨g,hg,hf,?_⟩
    intro x hx u
    let b := (baseFrame G c x hx).symm u
    exact (verticalRead G c x hx (t x b) (hb x b)).symm.trans
      ((he x hx b).trans (congrArg (fun a : B => g (c.total x,a))
        ((baseJacobian G c x hx).2.2.1 u)))
  · rintro ⟨hv,hh⟩
    have hb (x : X) (b : B) : barV (t x b) ∈ vertical01 G x :=
      (verticalTypes G x (t x b)).2.mpr (hv x b)
    refine ⟨fun x b => verticalBase G x (t x b) (hb x b),hb,?_⟩
    intro c
    obtain ⟨g,hg,hf,he⟩ := hh c
    refine ⟨g,hg,hf,?_⟩
    intro x hx b
    have ht := he x hx (baseD c.base (f x) b)
    rw [(baseJacobian G c x hx).2.2.2 b] at ht
    exact (verticalRead G c x hx (t x b) (hb x b)).trans ht

/-- The same condition in terms of vanishing barred coefficients.
The converse uses the adapted cover at every point. -/
lemma relativeFormInCharts (d : DbarField G) (hd : IsDbar G d)
    (t : Lift10 G) :
    t ∈ relativeForms G ↔
      (∀ x : X, ∀ b : B, cMap (proj G x) (t x b) = 0) ∧
      RelHol G t ∧
      ∀ (c : Coord G) (x : X), x ∈ c.total.source → ∀ b : B,
        readCoord (fiberD c.total x) (barV (t x b)) = 0 := by
  change IsRelativeForm G t ↔ _
  constructor
  · rintro ⟨hp,hb,hh⟩
    exact ⟨hp,hh,fun c x hx b =>
      ((chartKernel G d hd c x hx (barV (t x b))).mp (hb x b)).2⟩
  · rintro ⟨hp,hh,hb⟩
    refine ⟨hp,?_,hh⟩
    intro x b
    obtain ⟨c,hx⟩ := G.cover x
    apply (chartKernel G d hd c x hx (barV (t x b))).mpr
    refine ⟨?_,hb c x hx b⟩
    rw [cMap_barV, hp x b, barZero]

/-- The real vertical tangent vector underlying a column of the tensor. -/
def verticalColumn (t : ↥(relativeForms G)) (x : X) (b : B) :
    (proj G x).ker := by
  have ht : IsRelativeForm G t.val := t.property
  exact ⟨vr (t.val x b), (baseZero G x (t.val x b) (ht.1 x b)).1⟩

/-- Evaluation in an adapted frame using the inverse base Jacobian. -/
def chartCoeff (d : DbarField G) (hd : IsDbar G d)
    (t : ↥(relativeForms G)) (c : Coord G) (x : X)
    (hx : x ∈ c.total.source) (u : B) : V :=
  verticalFrame G d hd c x hx
    (verticalColumn G t x ((baseFrame G c x hx).symm u))

lemma chartCoeff_read (d : DbarField G) (hd : IsDbar G d)
    (t : ↥(relativeForms G)) (c : Coord G) (x : X)
    (hx : x ∈ c.total.source) (u : B) :
    chartCoeff G d hd t c x hx u =
      readCoord (fiberD c.total x) (t.val x ((baseFrame G c x hx).symm u)) := by
  let b := (baseFrame G c x hx).symm u
  have ht : IsRelativeForm G t.val := t.property
  exact (verticalRead G c x hx (t.val x b) (ht.2.1 x b)).symm

lemma chartCoeff_smooth (d : DbarField G) (hd : IsDbar G d)
    (t : ↥(relativeForms G)) (c : Coord G) :
    ∃ g : (B × V) × B → V,
      ContDiffOn ℝ ∞ g (c.total.target ×ˢ Set.univ) ∧
      FiberHolomorphic c.total.target g ∧
      ∀ (x : X) (hx : x ∈ c.total.source) (u : B),
        chartCoeff G d hd t c x hx u = g (c.total x,u) := by
  have ht : IsRelativeForm G t.val := t.property
  obtain ⟨g,hg,hf,he⟩ := ht.2.2 c
  refine ⟨g,hg,hf,?_⟩
  intro x hx u
  rw [chartCoeff_read, he x hx]
  exact congrArg (fun b : B => g (c.total x,b))
    ((baseJacobian G c x hx).2.2.1 u)

/-- The tensor transformation law of TransgressionForm_eq. The base
argument changes by ds_i composed with the inverse of ds_j, and the
vertical value changes by the J-linear vertical frame transition.
Both inverse Jacobians cancel in the intrinsic expression. -/
lemma chartCoeff_change (d : DbarField G) (hd : IsDbar G d)
    (t : ↥(relativeForms G)) (i j : Coord G) (x : X)
    (hi : x ∈ i.total.source) (hj : x ∈ j.total.source) (u : B) :
    chartCoeff G d hd t j x hj u =
      verticalFrame G d hd j x hj
        ((verticalFrame G d hd i x hi).symm
          (chartCoeff G d hd t i x hi
            (baseFrame G i x hi ((baseFrame G j x hj).symm u)))) := by
  unfold chartCoeff
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

private lemma pureOfBlocks (d : DbarField G) (hd : IsDbar G d) (p : Lift10 G)
    (hs : ∀ x : X, ∀ b : B, cMap (proj G x) (p x b) = incl10 b)
    (hh : RelHol G p)
    (hb : ∀ x : X, ∀ b : B, (vertical01 G x).mkQ (barV (p x b)) = d x b) :
    IsPureRH G d p := by
  refine ⟨⟨hs, ?_, ?_⟩, hh, hb⟩
  · intro c
    obtain ⟨g,hg,_,he⟩ := hh c
    exact ⟨g,hg,he⟩
  · intro c
    obtain ⟨g,hg,he⟩ := hd.2 c
    have h := (quotientFrame_iff G c (fun x b => d x b) g).mpr he
    exact ⟨g,hg,fun x hx b => h x hx b (barV (p x b)) (hb x b)⟩

/-- TransgressionForm_eq. The base components cancel, and equality of
the conjugate quotient classes gives equality of the barred vertical
coefficients. The unbarred coefficients subtract in every adapted
chart, with transformation law chartCoeff_change. -/
lemma differenceMem (d : DbarField G) (hd : IsDbar G d) (p q : RH G d) :
    p.val - q.val ∈ relativeForms G := by
  apply (relativeFormInCharts G d hd (p.val - q.val)).mpr
  refine ⟨?_, holSub G p.val q.val p.property.2.1 q.property.2.1, ?_⟩
  · intro x b
    change cMap (proj G x) (p.val x b - q.val x b) = 0
    rw [map_sub, p.property.1.1 x b, q.property.1.1 x b, sub_self]
  · intro c x hx b
    change readCoord (fiberD c.total x) (barV (p.val x b - q.val x b)) = 0
    have he := ((classCoordinates G d hd c x hx
      (barV (p.val x b)) (barV (q.val x b))).mp
        ((p.property.2.2 x b).trans (q.property.2.2 x b).symm)).2
    rw [barV_sub, readMinus, he, sub_self]

/-- The coefficient of the global difference is precisely the difference
of the two unbarred connection coefficients in the chosen base frame. -/
lemma transgressionCoeff (d : DbarField G) (hd : IsDbar G d) (p q : RH G d)
    (c : Coord G) (x : X) (hx : x ∈ c.total.source) (u : B) :
    chartCoeff G d hd ⟨p.val - q.val, differenceMem G d hd p q⟩ c x hx u =
      readCoord (fiberD c.total x) (p.val x ((baseFrame G c x hx).symm u)) -
      readCoord (fiberD c.total x) (q.val x ((baseFrame G c x hx).symm u)) := by
  rw [chartCoeff_read]
  exact readMinus (fiberD c.total x)
    (p.val x ((baseFrame G c x hx).symm u))
    (q.val x ((baseFrame G c x hx).symm u))

/-- Addition of any relatively holomorphic vertical form preserves the
splitting, relative holomorphicity and the prescribed Dolbeault operator. -/
lemma translated (d : DbarField G) (hd : IsDbar G d)
    (p : RH G d) (t : ↥(relativeForms G)) :
    IsPureRH G d (p.val + t.val) := by
  have ht : IsRelativeForm G t.val := t.property
  refine pureOfBlocks G d hd (p.val + t.val) ?_
    (holAdd G p.val t.val p.property.2.1 ht.2.2) ?_
  · intro x b
    change cMap (proj G x) (p.val x b + t.val x b) = incl10 b
    rw [map_add, p.property.1.1 x b, ht.1 x b, add_zero]
  · intro x b
    change (vertical01 G x).mkQ (barV (p.val x b + t.val x b)) = d x b
    have hzero : (vertical01 G x).mkQ (barV (t.val x b)) = 0 := by
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
      exact ht.2.1 x b
    rw [barV_add, map_add, hzero, add_zero]
    exact p.property.2.2 x b

/-- Translation from any chosen origin has subtraction of that origin
as its inverse. -/
def translateAt (d : DbarField G) (hd : IsDbar G d) (p : RH G d) :
    ↥(relativeForms G) ≃ RH G d where
  toFun t := ⟨p.val + t.val, translated G d hd p t⟩
  invFun q := ⟨q.val - p.val, differenceMem G d hd q p⟩
  left_inv t := by
    apply Subtype.ext
    change p.val + t.val - p.val = t.val
    abel
  right_inv q := by
    apply Subtype.ext
    change p.val + (q.val - p.val) = q.val
    abel

private lemma lcOfLift (p : Lift10 G) (hp : IsLift10 G p) (hh : RelHol G p) :
    IsLC G (induce G p) := by
  constructor
  · exact fun x b => ⟨p x b, hp.1 x b, rfl⟩
  · intro c
    obtain ⟨g,hg,hf,he⟩ := hh c
    refine ⟨g,hg,hf,?_⟩
    refine (quotientFrame_iff G c (fun x b => induce G p x b) g).mp ?_
    intro x hx b z hz
    have hm := (sameClass (vertical01 G x) z (p x b)).mp hz
    exact (read_same (proj G x) (G.J x) (G.square x) (fiberD c.total x)
      (c.fiber_holomorphic x hx) z (p x b) hm).trans (he x hx b)

/-- The existence and uniqueness calculations of Lemma 2.14 assemble
the two quotient splittings. Complex linearity follows from uniqueness.
The pointwise representatives require no additional regularity premise. -/
private lemma assemble (d : DbarField G) (hd : IsDbar G d)
    (a : AlmostField G) (ha : IsLC G a) :
    ∃ p : Lift10 G, induce G p = a ∧
      ∀ x : X, ∀ b : B, (vertical01 G x).mkQ (barV (p x b)) = d x b := by
  have hex : ∀ x : X, ∀ b : B, ∃ w : CVec (RealT B V x),
      (vertical01 G x).mkQ w = a x b ∧
      (vertical01 G x).mkQ (barV w) = d x b := by
    intro x b
    obtain ⟨u,hu,huq⟩ := ha.1 x b
    obtain ⟨v,hv,hvq⟩ := hd.1 x b
    have hc := (conjugateProjection G x b v).mp hv
    obtain ⟨w,hw⟩ := fits_exists (proj G x) (G.J x) (G.square x)
      u v (hc.trans hu.symm)
    exact ⟨w, ((sameClass (vertical01 G x) w u).mpr hw.1).trans huq,
      ((sameClass (vertical01 G x) (barV w) v).mpr hw.2).trans hvq⟩
  let w (x : X) (b : B) := (hex x b).choose
  have hw (x : X) (b : B) : (vertical01 G x).mkQ (w x b) = a x b :=
    (hex x b).choose_spec.1
  have kw (x : X) (b : B) : (vertical01 G x).mkQ (barV (w x b)) = d x b :=
    (hex x b).choose_spec.2
  let p : Lift10 G := fun x =>
    { toFun := w x
      map_add' := by
        intro b t
        apply blocksExt G x
        · simp only [hw, map_add]
        · simp only [kw, barV_add, map_add]
      map_smul' := by
        intro r b
        change w x (r • b) = r • w x b
        apply blocksExt G x
        · simp only [hw, map_smul]
        · rw [kw x (r • b), barV_smul, map_smul (vertical01 G x).mkQ, kw x b]
          exact (d x).map_smul' r b }
  refine ⟨p, ?_, ?_⟩
  · funext x
    apply LinearMap.ext
    intro b
    exact hw x b
  · exact kw

private lemma fixedLift (d : DbarField G) (hd : IsDbar G d)
    (a : AlmostField G) (ha : IsLC G a) :
    ∃ p : RH G d, induce G p.val = a := by
  obtain ⟨p,hp,hb⟩ := assemble G d hd a ha
  have cp (x : X) (b : B) : (vertical01 G x).mkQ (p x b) = a x b :=
    congrArg (fun t : AlmostField G => t x b) hp
  have hs (x : X) (b : B) : cMap (proj G x) (p x b) = incl10 b := by
    obtain ⟨c,hx⟩ := G.cover x
    obtain ⟨z,hz,hzq⟩ := ha.1 x b
    have he := ((classCoordinates G d hd c x hx (p x b) z).mp
      ((cp x b).trans hzq.symm)).1
    exact he.trans hz
  have hh : RelHol G p := by
    intro c
    obtain ⟨g,hg,hf,he⟩ := ha.2 c
    have h := (quotientFrame_iff G c (fun x b => a x b) g).mpr he
    exact ⟨g,hg,hf,fun x hx b => h x hx b (p x b) (cp x b)⟩
  exact ⟨⟨p,pureOfBlocks G d hd p hs hh hb⟩,hp⟩

/-- The quotient-coordinate lifting condition is equivalent to the
existence of a smooth relatively holomorphic lift. -/
lemma liftingCriterion (d : DbarField G) (hd : IsDbar G d) (a : AlmostField G) :
    IsLC G a ↔ ∃ p : Lift10 G, IsLift10 G p ∧ RelHol G p ∧ induce G p = a := by
  constructor
  · intro ha
    obtain ⟨p,hp⟩ := fixedLift G d hd a ha
    exact ⟨p.val,p.property.1,p.property.2.1,hp⟩
  · rintro ⟨p,hp,hh,rfl⟩
    exact lcOfLift G p hp hh

def toLC (d : DbarField G) (p : RH G d) : LC G :=
  ⟨induce G p.val, lcOfLift G p.val p.property.1 p.property.2.1⟩

private lemma toLCBijective (d : DbarField G) (hd : IsDbar G d) :
    Function.Bijective (toLC G d) := by
  constructor
  · intro p q h
    apply Subtype.ext
    funext x
    apply LinearMap.ext
    intro b
    apply blocksExt G x
    · exact congrArg (fun a : LC G => a.val x b) h
    · exact (p.property.2.2 x b).trans (q.property.2.2 x b).symm
  · intro a
    obtain ⟨p,hp⟩ := fixedLift G d hd a.val a.property
    refine ⟨p, ?_⟩
    apply Subtype.ext
    exact hp

/-- Li–Sheng, Lemma 2.18. For an arbitrary fixed Dolbeault operator,
the coset criterion and mutually inverse translation and difference
maps give the affine space modeled on A^{1,0}(S,f_* T_{X/S}) whenever
there is an origin. The two action laws are explicit. The quotient map
is an equivalence with the almost connections satisfying the lifting
condition, respects translation, and recovers both prescribed quotient
blocks in its inverse. This equivalence also applies to empty spaces. -/
theorem lemma218 (d : DbarField G) (hd : IsDbar G d) :
    (∀ p : RH G d, ∀ q : Lift10 G,
      IsPureRH G d q ↔ q - p.val ∈ relativeForms G) ∧
    (∃ tr : RH G d → (↥(relativeForms G) ≃ RH G d),
      (∀ (p : RH G d) (t : ↥(relativeForms G)), (tr p t).val = p.val + t.val) ∧
      (∀ p q : RH G d, ((tr p).symm q).val = q.val - p.val) ∧
      (∀ p : RH G d, tr p 0 = p) ∧
      (∀ (p : RH G d) (u v : ↥(relativeForms G)),
        tr p (u + v) = tr (tr p v) u)) ∧
    (∃ e : RH G d ≃ LC G,
      (∀ p : RH G d, (e p).val = induce G p.val) ∧
      (∀ (p : RH G d) (t : ↥(relativeForms G)),
        (e (translateAt G d hd p t)).val = (e p).val + induce G t.val) ∧
      ∀ (a : LC G) (x : X) (b : B),
        (vertical01 G x).mkQ ((e.symm a).val x b) = a.val x b ∧
        (vertical01 G x).mkQ (barV ((e.symm a).val x b)) = d x b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p q
    constructor
    · intro hq
      exact differenceMem G d hd ⟨q,hq⟩ p
    · intro ht
      have h : IsPureRH G d (p.val + (q - p.val)) :=
        translated G d hd p ⟨q - p.val,ht⟩
      rw [add_comm, sub_add_cancel] at h
      exact h
  · refine ⟨translateAt G d hd, ?_, ?_, ?_, ?_⟩
    · intro p t
      rfl
    · intro p q
      rfl
    · intro p
      apply Subtype.ext
      change p.val + 0 = p.val
      exact add_zero _
    · intro p u v
      apply Subtype.ext
      change p.val + (u.val + v.val) = (p.val + v.val) + u.val
      abel
  · let e : RH G d ≃ LC G := Equiv.ofBijective (toLC G d) (toLCBijective G d hd)
    refine ⟨e, ?_, ?_, ?_⟩
    · intro p
      rfl
    · intro p t
      exact map_add (induce G) p.val t.val
    · intro a x b
      exact ⟨congrArg (fun t : LC G => t.val x b) (e.apply_symm_apply a),
        (e.symm a).property.2.2 x b⟩

end NzLean.ComplexGeometry.AffineRH218

end