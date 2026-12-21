import NonlinearBKNMorphism.Geometry.AssociatedBundles.PrincipalHorizontalProducts
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms

/-!
The infinitesimal action on an associated bundle.

Source arXiv:2602.13838v3, Associated bundles, Lemma 2.28,
`lem:tau_associated`, equations `eq:morphism_tau` and `eq:morphism_tau_hat`.

We use the canonical identifications preceding the lemma. The effective
adjoint representation is the quotient by the kernel of the infinitesimal
action. Sections of the direct image are equivariant families of holomorphic
tangent fields, smooth jointly in the principal and fiber variables.
This regularity condition also works for infinite-dimensional H⁰.

The base, group and fiber use PaperGeometry's ComplexManifold. The principal
trivializations are real smooth. Tangent vectors are expressed in preferred
charts. The negative differential of the orbit map is the complex tangent
component of the derivative of the negative exponential curve in the paper.

The parent result is Lemma 2.28. The comparison in Theorem 1.16, also
numbered 6.32, still requires the geometric construction of the moduli
spaces and the nonabelian Hodge comparison for arbitrary curve families.
-/

noncomputable section

open Filter TopologicalSpace NonlinearHodge NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff Topology Classical

namespace NzLean.Arithmetic.AssociatedTau

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

universe u v

abbrev frame (M : ComplexManifold.{u}) (x : M.carrier) := chartAt M.model x

def center (M : ComplexManifold.{u}) (x : M.carrier) : M.model := frame M x x

def back (M : ComplexManifold.{u}) (x : M.carrier) (z : M.model) : M.carrier :=
  (frame M x).symm z

theorem here (M : ComplexManifold.{u}) (x : M.carrier) : x ∈ (frame M x).source :=
  mem_chart_source _ _

theorem back_center (M : ComplexManifold.{u}) (x : M.carrier) :
    back M x (center M x) = x := (frame M x).left_inv (here M x)

def coord (M N : ComplexManifold.{u}) (x : M.carrier) (y : N.carrier)
    (f : M.carrier → N.carrier) (z : M.model) : N.model :=
  frame N y (f (back M x z))

/-- The differential from the preferred input chart to a specified output chart. -/
def jac (M N : ComplexManifold.{u}) (x : M.carrier) (y : N.carrier)
    (f : M.carrier → N.carrier) : M.model →L[ℂ] N.model :=
  fderiv ℂ (coord M N x y f) (center M x)

/-- Holomorphy in a specified pair of charts, including the chart domain condition. -/
def Regular (M N : ComplexManifold.{u}) (x : M.carrier) (y : N.carrier)
    (f : M.carrier → N.carrier) : Prop :=
  (∀ᶠ z in 𝓝 (center M x), f (back M x z) ∈ (frame N y).source) ∧
  ContDiffAt ℂ ∞ (coord M N x y f) (center M x)

/-- The product-chart definition of a holomorphic map of two variables. -/
def HolTwo (M N K : ComplexManifold.{u}) (f : M.carrier → N.carrier → K.carrier) : Prop :=
  ∀ x y c, f x y ∈ (frame K c).source →
    (∀ᶠ z in 𝓝 (center M x, center N y),
      f (back M x z.1) (back N y z.2) ∈ (frame K c).source) ∧
    ContDiffAt ℂ ∞ (fun z : M.model × N.model =>
      frame K c (f (back M x z.1) (back N y z.2))) (center M x, center N y)

section ChainRule

variable {M N K : ComplexManifold.{u}} {f : M.carrier → N.carrier → K.carrier}

private theorem fixSecond (h : HolTwo M N K f) (x : M.carrier) (y : N.carrier)
    (c : K.carrier) (hc : f x y ∈ (frame K c).source) :
    Regular M K x c (fun a => f a y) := by
  have ht : ContDiffAt ℂ ∞ (fun t : M.model => (t, center N y)) (center M x) := by
    fun_prop
  constructor
  · filter_upwards [ht.continuousAt.eventually (h x y c hc).1] with t ht'
    simpa only [back_center] using ht'
  · have hd := (h x y c hc).2.comp (center M x) ht
    simp only [Function.comp_def, back_center] at hd
    change ContDiffAt ℂ ∞ (fun z : M.model => frame K c (f (back M x z) y))
      (center M x)
    exact hd

private theorem fixFirst (h : HolTwo M N K f) (x : M.carrier) (y : N.carrier)
    (c : K.carrier) (hc : f x y ∈ (frame K c).source) :
    Regular N K y c (fun a => f x a) := by
  have ht : ContDiffAt ℂ ∞ (fun t : N.model => (center M x,t)) (center N y) := by
    fun_prop
  constructor
  · filter_upwards [ht.continuousAt.eventually (h x y c hc).1] with t ht'
    simpa only [back_center] using ht'
  · have hd := (h x y c hc).2.comp (center N y) ht
    simp only [Function.comp_def, back_center] at hd
    change ContDiffAt ℂ ∞ (fun z : N.model => frame K c (f x (back N y z)))
      (center N y)
    exact hd

private theorem regular_comp {x : M.carrier} {y : N.carrier} {c : K.carrier}
    {a : M.carrier → N.carrier} {b : N.carrier → K.carrier}
    (ha : Regular M N x y a) (hb : Regular N K y c b) (hxy : a x = y) :
    Regular M K x c (b ∘ a) ∧
    jac M K x c (b ∘ a) = (jac N K y c b).comp (jac M N x y a) := by
  let F := coord M N x y a
  let H := coord N K y c b
  have hF : ContDiffAt ℂ ∞ F (center M x) := ha.2
  have h0 : F (center M x) = center N y := by
    change frame N y (a (back M x (center M x))) = center N y
    rw [back_center, hxy]
    rfl
  have hH : ContDiffAt ℂ ∞ H (F (center M x)) := by
    rw [h0]
    exact hb.2
  have cancel : ∀ᶠ z in 𝓝 (center M x), back N y (F z) = a (back M x z) := by
    filter_upwards [ha.1] with z hz
    exact (frame N y).left_inv hz
  have eq : coord M K x c (b ∘ a) =ᶠ[𝓝 (center M x)] H ∘ F := by
    filter_upwards [cancel] with z hz
    change frame K c (b (a (back M x z))) = frame K c (b (back N y (F z)))
    rw [hz]
  constructor
  · constructor
    · have hdom : ∀ᶠ w in 𝓝 (F (center M x)), b (back N y w) ∈ (frame K c).source := by
        rw [h0]
        exact hb.1
      filter_upwards [cancel, hF.continuousAt.eventually hdom] with z hz h
      change b (a (back M x z)) ∈ (frame K c).source
      rw [← hz]
      exact h
    · exact (hH.comp (center M x) hF).congr_of_eventuallyEq eq
  · change fderiv ℂ (coord M K x c (b ∘ a)) (center M x) =
      (fderiv ℂ H (center N y)).comp (fderiv ℂ F (center M x))
    rw [eq.fderiv_eq, fderiv_comp (center M x)
      (hH.differentiableAt (by simp)) (hF.differentiableAt (by simp)), h0]

end ChainRule

/-- Tangent components in the chart centered at c of a field given in the
preferred tangent coordinates at each point. -/
def component (Y : ComplexManifold.{u}) (c : Y.carrier) (z : Y.model) :
    (Y.carrier → Y.model) →ₗ[ℂ] Y.model :=
  (jac Y Y (back Y c z) c id).toLinearMap.comp
    (LinearMap.proj (back Y c z) : (Y.carrier → Y.model) →ₗ[ℂ] Y.model)

theorem component_center (Y : ComplexManifold.{u}) (c : Y.carrier)
    (w : Y.carrier → Y.model) : component Y c (center Y c) w = w c := by
  have h : coord Y Y c c id =ᶠ[𝓝 (center Y c)] (id : Y.model → Y.model) := by
    filter_upwards [(frame Y c).open_target.mem_nhds
      ((frame Y c).map_source (here Y c))] with z hz
    exact (frame Y c).right_inv hz
  change jac Y Y (back Y c (center Y c)) c id (w (back Y c (center Y c))) = w c
  simp only [back_center, jac, h.fderiv_eq, fderiv_id, ContinuousLinearMap.id_apply]

/-- Global holomorphic sections of the complex tangent bundle of Y. -/
def H0 (Y : ComplexManifold.{u}) : Submodule ℂ (Y.carrier → Y.model) where
  carrier := {w | ∀ c, ContDiffAt ℂ ∞ (fun z => component Y c z w) (center Y c)}
  zero_mem' := by
    intro c
    simp only [map_zero]
    exact contDiffAt_const
  add_mem' := by
    intro a b ha hb c
    simp only [map_add]
    exact (ha c).add (hb c)
  smul_mem' := by
    intro a w hw c
    simp only [map_smul]
    have ha : ContDiffAt ℂ ∞ (fun _ : Y.model => a) (center Y c) := contDiffAt_const
    exact ha.smul (hw c)

/-- Complex Lie group operations expressed in manifold charts. -/
def ComplexGroup (G : ComplexManifold.{u}) [Group G.carrier] : Prop :=
  HolTwo G G G (fun g k => g * k) ∧
  ∀ x c : G.carrier, x⁻¹ ∈ (frame G c).source → Regular G G x c (fun g => g⁻¹)

abbrev HolAction (G Y : ComplexManifold.{u}) [Group G.carrier]
    [MulAction G.carrier Y.carrier] : Prop := HolTwo G Y Y (fun g y => g • y)

def conjugation (G : ComplexManifold.{u}) [Group G.carrier] (g k : G.carrier) :=
  g * k * g⁻¹

def adjoint (G : ComplexManifold.{u}) [Group G.carrier] (g : G.carrier) :
    G.model →ₗ[ℂ] G.model := (jac G G 1 1 (conjugation G g)).toLinearMap

def leftDerivative (G Y : ComplexManifold.{u}) [Group G.carrier]
    [MulAction G.carrier Y.carrier] (g : G.carrier) (y : Y.carrier) :=
  jac Y Y y (g • y) (fun z => g • z)

/-- The minus sign is the convention of exp(-tξ) in the paper. -/
def infinitesimal (G Y : ComplexManifold.{u}) [Group G.carrier]
    [MulAction G.carrier Y.carrier] : G.model →ₗ[ℂ] (Y.carrier → Y.model) :=
  LinearMap.pi fun y => -(jac G Y 1 y (fun g => g • y)).toLinearMap

section Action

variable {G Y : ComplexManifold.{u}} [Group G.carrier] [MulAction G.carrier Y.carrier]

private theorem conjugation_regular (hg : ComplexGroup G) (g : G.carrier) :
    Regular G G 1 1 (conjugation G g) := by
  have l := fixFirst hg.1 g 1 (g * 1) (here G (g * 1))
  have r := fixSecond hg.1 (g * 1) g⁻¹ 1 (by
    simpa only [mul_one, mul_inv_cancel] using here G 1)
  exact (regular_comp l r rfl).1

private theorem adjoint_mul (hg : ComplexGroup G) (g k : G.carrier) (ξ : G.model) :
    adjoint G (g * k) ξ = adjoint G g (adjoint G k ξ) := by
  have d := (regular_comp (conjugation_regular hg k) (conjugation_regular hg g)
    (by simp [conjugation])).2
  have eq : conjugation G g ∘ conjugation G k = conjugation G (g * k) := by
    funext t
    simp only [Function.comp_apply, conjugation, mul_inv_rev, mul_assoc]
  rw [eq] at d
  exact congrArg (fun L : G.model →L[ℂ] G.model => L ξ) d

private theorem orbit_regular (h : HolAction G Y) (y c : Y.carrier)
    (hc : y ∈ (frame Y c).source) : Regular G Y 1 c (fun g => g • y) :=
  fixSecond h 1 y c (by simpa only [one_smul] using hc)

private theorem orbit_components (h : HolAction G Y) (y c : Y.carrier)
    (hc : y ∈ (frame Y c).source) (ξ : G.model) :
    jac Y Y y c id (infinitesimal G Y ξ y) = -(jac G Y 1 c (fun g => g • y) ξ) := by
  have hr : Regular Y Y y c id := by
    have t := fixFirst h (1 : G.carrier) y c (by simpa only [one_smul] using hc)
    change Regular Y Y y c (fun z => z)
    simpa only [one_smul] using t
  have e := (regular_comp (orbit_regular h y y (here Y y)) hr (one_smul G.carrier y)).2
  change jac G Y 1 c (fun t => t • y) =
    (jac Y Y y c id).comp (jac G Y 1 y (fun t => t • y)) at e
  change jac Y Y y c id (-(jac G Y 1 y (fun t => t • y) ξ)) = _
  rw [e, map_neg, ContinuousLinearMap.comp_apply]

/-- Differentiating the holomorphic action in its group variable produces
a holomorphic vector field, including when H⁰ is infinite-dimensional. -/
private theorem infinitesimal_mem (h : HolAction G Y) (ξ : G.model) :
    infinitesimal G Y ξ ∈ H0 Y := by
  intro c
  let F : Y.model → G.model → Y.model := fun z t =>
    frame Y c (back G 1 t • back Y c z)
  have ha := (h 1 c c (by simpa only [one_smul] using here Y c)).2
  have hs : ContDiffAt ℂ ∞ (fun z : Y.model × G.model => (z.2,z.1))
      (center Y c, center G 1) := by fun_prop
  have hswap := ha.comp (center Y c, center G 1) hs
  have hF : ContDiffAt ℂ ∞ (Function.uncurry F) (center Y c, center G 1) := hswap
  have hc : ContDiffAt ℂ ∞ (fun _ : Y.model => center G 1) (center Y c) :=
    contDiffAt_const
  have hd : ContDiffAt ℂ ∞ (fun z => fderiv ℂ (F z) (center G 1)) (center Y c) :=
    hF.fderiv hc (by simp)
  have hv : ContDiffAt ℂ ∞ (fun z => -(fderiv ℂ (F z) (center G 1) ξ)) (center Y c) :=
    (hd.clm_apply contDiffAt_const).neg
  apply hv.congr_of_eventuallyEq
  filter_upwards [(frame Y c).open_target.mem_nhds
    ((frame Y c).map_source (here Y c))] with z hz
  exact orbit_components h (back Y c z) c ((frame Y c).symm.map_source hz) ξ

def tau0 (h : HolAction G Y) : G.model →ₗ[ℂ] H0 Y :=
  (infinitesimal G Y).codRestrict (H0 Y) (infinitesimal_mem h)

/-- The chain rule for conjugation followed by the orbit map gives the
push-forward identity used in the descent calculation. -/
theorem equivariant (hg : ComplexGroup G) (h : HolAction G Y) (g : G.carrier)
    (ξ : G.model) (y : Y.carrier) :
    (tau0 h (adjoint G g ξ)).val (g • y) = leftDerivative G Y g y ((tau0 h ξ).val y) := by
  have a := (regular_comp (conjugation_regular hg g)
    (orbit_regular h (g • y) (g • y) (here Y (g • y)))
    (by simp [conjugation])).2
  have b := (regular_comp (orbit_regular h y y (here Y y))
    (fixFirst h g y (g • y) (here Y (g • y))) (one_smul G.carrier y)).2
  have e : (fun t : G.carrier => t • (g • y)) ∘ conjugation G g =
      (fun z : Y.carrier => g • z) ∘ (fun t : G.carrier => t • y) := by
    funext t
    simp only [Function.comp_apply, conjugation, mul_smul, inv_smul_smul]
  rw [e] at a
  have d := a.symm.trans b
  change -(jac G Y 1 (g • y) (fun t => t • (g • y))
      (jac G G 1 1 (conjugation G g) ξ)) =
    jac Y Y y (g • y) (fun z => g • z) (-(jac G Y 1 y (fun t => t • y) ξ))
  rw [map_neg]
  exact congrArg (fun L : G.model →L[ℂ] Y.model => -(L ξ)) d

/-- The identification before Lemma 2.28 gives Lie(N) = ker τ₀. -/
abbrev ineffective (h : HolAction G Y) := LinearMap.ker (tau0 h)

abbrev Effective (h : HolAction G Y) := G.model ⧸ ineffective h

def quotientMap (h : HolAction G Y) : G.model →ₗ[ℂ] Effective h :=
  (ineffective h).mkQ

def tauHat0 (h : HolAction G Y) : Effective h →ₗ[ℂ] H0 Y :=
  (LinearMap.range (tau0 h)).subtype.comp (tau0 h).quotKerEquivRange.toLinearMap

theorem tauHat0_quotient (h : HolAction G Y) (ξ : G.model) :
    tauHat0 h (quotientMap h ξ) = tau0 h ξ := by
  rfl

theorem tauHat0_injective (h : HolAction G Y) : Function.Injective (tauHat0 h) := by
  intro a b hab
  apply (tau0 h).quotKerEquivRange.injective
  exact Subtype.ext hab

theorem quotient_zero_iff (h : HolAction G Y) (ξ : G.model) :
    quotientMap h ξ = 0 ↔ ξ ∈ ineffective h := by
  change quotientMap h ξ = 0 ↔ tau0 h ξ = 0
  constructor
  · intro he
    rw [← tauHat0_quotient h ξ, he, map_zero]
  · intro he
    apply tauHat0_injective h
    rw [tauHat0_quotient, he, map_zero]

theorem ineffective_invariant (hg : ComplexGroup G) (h : HolAction G Y)
    (g : G.carrier) {ξ : G.model} (hξ : ξ ∈ ineffective h) :
    adjoint G g ξ ∈ ineffective h := by
  change tau0 h ξ = 0 at hξ
  change tau0 h (adjoint G g ξ) = 0
  apply Subtype.ext
  funext z
  have e := equivariant hg h g ξ (g⁻¹ • z)
  rw [smul_inv_smul, hξ] at e
  exact e.trans (map_zero (leftDerivative G Y g (g⁻¹ • z)))

end Action

/-! Smoothness in finite-dimensional coefficient spaces is tested in all
linear coordinates. For families of holomorphic fields we use joint real
smoothness in the parameter and fiber variables. -/

section Smoothness

variable {D : Type u} [NormedAddCommGroup D] [NormedSpace ℝ D]

def smoothCoordinates (V : Type u) [AddCommGroup V] [Module ℂ V] (x : D) :
    Submodule ℂ (D → V) where
  carrier := {a | ∀ l : Module.Dual ℂ V, ContDiffAt ℝ ∞ (fun z => l (a z)) x}
  zero_mem' := by
    intro l
    change ContDiffAt ℝ ∞ (fun _ : D => l 0) x
    exact contDiffAt_const
  add_mem' := by
    intro a b ha hb l
    change ContDiffAt ℝ ∞ (fun z => l (a z + b z)) x
    simp only [map_add]
    exact (ha l).add (hb l)
  smul_mem' := by
    intro c a ha l
    change ContDiffAt ℝ ∞ (fun z => l (c • a z)) x
    simp only [map_smul]
    have hc : ContDiffAt ℝ ∞ (fun _ : D => c) x := contDiffAt_const
    have hl : ContDiffAt ℝ ∞ (fun z => l (a z)) x := ha l
    have ht := hc.smul hl
    exact ht

def smoothFields (Y : ComplexManifold.{u}) (x : D) : Submodule ℂ (D → H0 Y) where
  carrier := {a | ∀ c, ContDiffAt ℝ ∞
    (fun z : D × Y.model => component Y c z.2 (a z.1).val) (x,center Y c)}
  zero_mem' := by
    intro c
    change ContDiffAt ℝ ∞ (fun z : D × Y.model => component Y c z.2 0) (x,center Y c)
    simp only [map_zero]
    exact contDiffAt_const
  add_mem' := by
    intro a b ha hb c
    change ContDiffAt ℝ ∞ (fun z : D × Y.model =>
      component Y c z.2 ((a z.1).val + (b z.1).val)) (x,center Y c)
    simp only [map_add]
    exact (ha c).add (hb c)
  smul_mem' := by
    intro r a ha c
    change ContDiffAt ℝ ∞ (fun z : D × Y.model =>
      component Y c z.2 (r • (a z.1).val)) (x,center Y c)
    simp only [map_smul]
    have hr : ContDiffAt ℝ ∞ (fun _ : D × Y.model => r) (x,center Y c) :=
      contDiffAt_const
    exact hr.smul (ha c)

private theorem smooth_sum {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ι : Type v} {x : D} (t : ι → D → W) (ht : ∀ i, ContDiffAt ℝ ∞ (t i) x)
    (s : Finset ι) : ContDiffAt ℝ ∞ (fun z => ∑ i ∈ s, t i z) x := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact contDiffAt_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (ht i).add ih

variable {V : Type u} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {Y : ComplexManifold.{u}} {x : D} {a : D → V}

/-- A finite-dimensional linear family of holomorphic fields is smooth
jointly with the evaluation point. No finiteness of H⁰ is required. -/
theorem smoothFields_of_coordinates (T : V →ₗ[ℂ] H0 Y)
    (ha : a ∈ smoothCoordinates V x) : (fun z => T (a z)) ∈ smoothFields Y x := by
  intro c
  let b := Module.finBasis ℂ V
  let t (i : Fin (Module.finrank ℂ V)) (z : D × Y.model) :=
    b.coord i (a z.1) • component Y c z.2 (T (b i)).val
  have ht (i : Fin (Module.finrank ℂ V)) : ContDiffAt ℝ ∞ (t i) (x,center Y c) := by
    have hl := ha (b.coord i)
    have hv : ContDiffAt ℝ ∞ (fun z => component Y c z (T (b i)).val) (center Y c) :=
      ((T (b i)).property c).restrict_scalars ℝ
    exact (hl.comp (x,center Y c) contDiffAt_fst).smul
      (hv.comp (x,center Y c) contDiffAt_snd)
  have hs := smooth_sum t ht Finset.univ
  apply hs.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro z
  let L : V →ₗ[ℂ] Y.model := (component Y c z.2).comp ((H0 Y).subtype.comp T)
  change L (a z.1) = ∑ i, b.coord i (a z.1) • L (b i)
  have e := congrArg L (b.sum_repr (a z.1))
  simp only [map_sum, map_smul] at e
  exact e.symm

/-- Evaluation at fixed fiber points separates fields. The annihilator
argument recovers all smooth coordinates of a finite-dimensional family. -/
theorem coordinates_of_smoothFields (T : V →ₗ[ℂ] H0 Y) (hinj : Function.Injective T)
    (ha : (fun z => T (a z)) ∈ smoothFields Y x) : a ∈ smoothCoordinates V x := by
  let L : Submodule ℂ (Module.Dual ℂ V) := {
    carrier := {l | ContDiffAt ℝ ∞ (fun z => l (a z)) x}
    zero_mem' := by
      change ContDiffAt ℝ ∞ (fun _ : D => (0 : ℂ)) x
      exact contDiffAt_const
    add_mem' := by
      intro f g hf hg
      change ContDiffAt ℝ ∞ (fun z => f (a z)) x at hf
      change ContDiffAt ℝ ∞ (fun z => g (a z)) x at hg
      change ContDiffAt ℝ ∞ (fun z => f (a z) + g (a z)) x
      exact hf.add hg
    smul_mem' := by
      intro c l hl
      change ContDiffAt ℝ ∞ (fun z => c • l (a z)) x
      have hc : ContDiffAt ℝ ∞ (fun _ : D => c) x := contDiffAt_const
      have hl' : ContDiffAt ℝ ∞ (fun z => l (a z)) x := hl
      have ht := hc.smul hl'
      exact ht }
  have test (y : Y.carrier) (l : Module.Dual ℂ Y.model) :
      l.comp ((LinearMap.proj y : (Y.carrier → Y.model) →ₗ[ℂ] Y.model).comp
        ((H0 Y).subtype.comp T)) ∈ L := by
    have hs : ContDiffAt ℝ ∞ (fun z : D => (z,center Y y)) x := by fun_prop
    have hv : ContDiffAt ℝ ∞ (fun z => (T (a z)).val y) x := by
      have e := (ha y).comp x hs
      change ContDiffAt ℝ ∞ (fun z => component Y y (center Y y) (T (a z)).val) x at e
      simpa only [component_center] using e
    have hl : ContDiff ℝ ∞ (fun v : Y.model => l v) :=
      (l.toContinuousLinearMap.restrictScalars ℝ).contDiff
    have he := hl.contDiffAt.comp x hv
    exact he
  have ann : L.dualCoannihilator = ⊥ := by
    refine L.dualCoannihilator.eq_bot_iff.mpr ?_
    intro w hw
    apply hinj
    rw [map_zero]
    apply Subtype.ext
    funext y
    change (T w).val y = 0
    let b := Module.finBasis ℂ Y.model
    apply b.repr.injective
    rw [map_zero]
    apply Finsupp.ext
    intro i
    exact (Submodule.mem_dualCoannihilator w).mp hw _ (test y (b.coord i))
  have top : L = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := L), ann,
      Submodule.dualAnnihilator_bot]
  intro l
  change l ∈ L
  simp [top]

end Smoothness

/-! The equivariant-map presentation of sections over arbitrary opens.
Maps are extended by zero outside the inverse image of the open.
Regularity is imposed only over that open. -/

/-- A smooth principal bundle in equivariant local trivializations.
The projection, action and trivializations are all real smooth. -/
structure SmoothPrincipal (S G : ComplexManifold.{u}) [Group G.carrier]
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Type u) [TopologicalSpace P] [ChartedSpace E P] where
  manifold : IsManifold 𝓘(ℝ,E) ∞ P
  projection : P → S.carrier
  smooth : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,S.model) ∞ projection
  right : P → G.carrier → P
  rightSmooth : ContMDiff (ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,G.model)) 𝓘(ℝ,E) ∞
    (fun z : P × G.carrier => right z.1 z.2)
  over (p g) : projection (right p g) = projection p
  unit (p) : right p 1 = p
  assoc (p g k) : right (right p g) k = right p (g * k)
  triv : S.carrier → Bundle.Trivialization G.carrier projection
  covers (s) : s ∈ (triv s).baseSet
  forward (s p) : p ∈ (triv s).source → ContMDiffAt 𝓘(ℝ,E)
    (ModelWithCorners.prod 𝓘(ℝ,S.model) 𝓘(ℝ,G.model)) ∞ (triv s) p
  inverse (s z) : z ∈ (triv s).target → ContMDiffAt
    (ModelWithCorners.prod 𝓘(ℝ,S.model) 𝓘(ℝ,G.model)) 𝓘(ℝ,E) ∞
    (triv s).toOpenPartialHomeomorph.symm z
  label (s p) : p ∈ (triv s).source → ∀ g,
    ((triv s) (right p g)).2 = ((triv s) p).2 * g

/-- A linear transition relation and a local regularity condition.
The three concrete rules below specify these data explicitly. -/
structure SectionRule (G : ComplexManifold.{u}) (E V : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup V] [Module ℂ V] where
  relation : G.carrier → Submodule ℂ (V × V)
  regular : E → Submodule ℂ (E → V)
  locality (x : E) (a b : E → V) : a =ᶠ[𝓝 x] b → a ∈ regular x → b ∈ regular x

structure Respects {G : ComplexManifold.{u}} {E V W : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (A : SectionRule G E V) (C : SectionRule G E W) (L : V →ₗ[ℂ] W) : Prop where
  transition (g : G.carrier) (a b : V) :
    (a,b) ∈ A.relation g → (L a,L b) ∈ C.relation g
  smooth (x : E) (a : E → V) : a ∈ A.regular x → (fun z => L (a z)) ∈ C.regular x

section Rules

variable (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]

def coordinateRule (G : ComplexManifold.{u}) {V : Type u} [AddCommGroup V] [Module ℂ V]
    (R : G.carrier → Submodule ℂ (V × V)) : SectionRule G E V where
  relation := R
  regular := smoothCoordinates V
  locality := by
    intro x a b hab ha l
    apply (ha l).congr_of_eventuallyEq
    filter_upwards [hab] with z hz
    rw [hz]

/-- Image of the graph of a transition under a linear quotient in both factors. -/
def graphImage {V W : Type u} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (q : V →ₗ[ℂ] W) (L : V →ₗ[ℂ] V) :
    Submodule ℂ (W × W) := LinearMap.range (q.prod (q.comp L))

theorem graphImage_iff {V W : Type u} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (q : V →ₗ[ℂ] W) (L : V →ₗ[ℂ] V) (a b : W) :
    (a,b) ∈ graphImage q L ↔ ∃ x, q x = a ∧ q (L x) = b := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x,congrArg Prod.fst hx,congrArg Prod.snd hx⟩
  · rintro ⟨x,hx,hy⟩
    exact ⟨x,Prod.ext hx hy⟩

abbrev adjointRule (G : ComplexManifold.{u}) [Group G.carrier] :
    SectionRule G E G.model :=
  coordinateRule E G (fun g => graphImage
    (LinearMap.id : G.model →ₗ[ℂ] G.model) (adjoint G g))

abbrev effectiveRule {G Y : ComplexManifold.{u}} [Group G.carrier]
    [MulAction G.carrier Y.carrier] (h : HolAction G Y) : SectionRule G E (Effective h) :=
  coordinateRule E G (fun g => graphImage (quotientMap h) (adjoint G g))

/-- The push-forward law evaluated at the translate of y. -/
def pushRelation (G Y : ComplexManifold.{u}) [Group G.carrier]
    [MulAction G.carrier Y.carrier] (g : G.carrier) : Submodule ℂ (H0 Y × H0 Y) where
  carrier := {a | ∀ y, a.2.val (g • y) = leftDerivative G Y g y (a.1.val y)}
  zero_mem' := fun y => (map_zero (leftDerivative G Y g y)).symm
  add_mem' := by
    intro a b ha hb y
    change a.2.val (g • y) + b.2.val (g • y) =
      leftDerivative G Y g y (a.1.val y + b.1.val y)
    rw [ha y, hb y, map_add]
  smul_mem' := by
    intro c a ha y
    change c • a.2.val (g • y) = leftDerivative G Y g y (c • a.1.val y)
    rw [ha y, map_smul]

def fieldRule (G Y : ComplexManifold.{u}) [Group G.carrier]
    [MulAction G.carrier Y.carrier] : SectionRule G E (H0 Y) where
  relation := pushRelation G Y
  regular := smoothFields Y
  locality := by
    intro x a b hab ha c
    have he : ∀ᶠ z in 𝓝 (x,center Y c), a z.1 = b z.1 :=
      (continuousAt_fst : ContinuousAt (fun z : E × Y.model => z.1)
        (x,center Y c)).eventually hab
    apply (ha c).congr_of_eventuallyEq
    filter_upwards [he] with z hz
    rw [hz]

variable {G Y : ComplexManifold.{u}} [Group G.carrier] [MulAction G.carrier Y.carrier]

/-- Invariance of the kernel makes the quotient transition independent
of the chosen Lie algebra representative. -/
theorem quotient_transition (hg : ComplexGroup G) (h : HolAction G Y)
    (g : G.carrier) (ξ : G.model) (w : Effective h)
    (hw : (quotientMap h ξ,w) ∈ graphImage (quotientMap h) (adjoint G g)) :
    quotientMap h (adjoint G g ξ) = w := by
  obtain ⟨η,hη,hout⟩ := (graphImage_iff (quotientMap h) (adjoint G g)
    (quotientMap h ξ) w).mp hw
  have d : ξ - η ∈ ineffective h := by
    apply (quotient_zero_iff h (ξ - η)).mp
    rw [map_sub, hη, sub_self]
  have hd := (quotient_zero_iff h (adjoint G g (ξ - η))).mpr
    (ineffective_invariant hg h g d)
  rw [map_sub (adjoint G g), map_sub (quotientMap h)] at hd
  exact (sub_eq_zero.mp hd).trans hout

theorem quotient_respects (h : HolAction G Y) :
    Respects (adjointRule E G) (effectiveRule E h) (quotientMap h) := by
  constructor
  · intro g v w hv
    obtain ⟨ξ,hv',hw'⟩ := (graphImage_iff
      (LinearMap.id : G.model →ₗ[ℂ] G.model) (adjoint G g) v w).mp hv
    exact (graphImage_iff (quotientMap h) (adjoint G g) _ _).mpr
      ⟨ξ,congrArg (quotientMap h) hv',congrArg (quotientMap h) hw'⟩
  · intro x a ha l
    exact ha (l.comp (quotientMap h))

/-- Both directions of the transition law. The reverse implication uses
injectivity of the infinitesimal action on the quotient and inverse translation. -/
theorem effective_transition_iff (hg : ComplexGroup G) (h : HolAction G Y)
    (g : G.carrier) (v w : Effective h) :
    (v,w) ∈ graphImage (quotientMap h) (adjoint G g) ↔
      (tauHat0 h v,tauHat0 h w) ∈ pushRelation G Y g := by
  constructor
  · intro hv
    obtain ⟨ξ,hv',hw'⟩ := (graphImage_iff (quotientMap h) (adjoint G g) v w).mp hv
    rw [← hv', ← hw', tauHat0_quotient, tauHat0_quotient]
    exact equivariant hg h g ξ
  · intro he
    change ∀ y, (tauHat0 h w).val (g • y) =
      leftDerivative G Y g y ((tauHat0 h v).val y) at he
    obtain ⟨ξ,hξ⟩ := (ineffective h).mkQ_surjective v
    change quotientMap h ξ = v at hξ
    refine (graphImage_iff (quotientMap h) (adjoint G g) v w).mpr
      ⟨ξ,hξ,tauHat0_injective h ?_⟩
    rw [tauHat0_quotient]
    apply Subtype.ext
    funext z
    have a := equivariant hg h g ξ (g⁻¹ • z)
    have b := he (g⁻¹ • z)
    rw [smul_inv_smul] at a
    rw [smul_inv_smul, ← hξ, tauHat0_quotient] at b
    exact a.trans b.symm

theorem effective_respects (hg : ComplexGroup G) (h : HolAction G Y) :
    Respects (effectiveRule E h) (fieldRule E G Y) (tauHat0 h) := by
  constructor
  · intro g a b hab
    exact (effective_transition_iff hg h g a b).mp hab
  · intro x a ha
    exact smoothFields_of_coordinates (tauHat0 h) ha

theorem tau_respects (hg : ComplexGroup G) (h : HolAction G Y) :
    Respects (adjointRule E G) (fieldRule E G Y) (tau0 h) := by
  constructor
  · intro g a b hab
    have hq := (quotient_respects E h).transition g a b hab
    have ht := (effective_respects E hg h).transition g _ _ hq
    rw [tauHat0_quotient, tauHat0_quotient] at ht
    exact ht
  · intro x a ha
    exact smoothFields_of_coordinates (tau0 h) ha

end Rules

section Sections

variable {S G : ComplexManifold.{u}} [Group G.carrier]
  {E P V W : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace P] [ChartedSpace E P]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (B : SmoothPrincipal S G E P)

/-- Equivariance uses the inverse group element for a principal right action. -/
def Sec (A : SectionRule G E V) (U : Opens S.carrier) : Submodule ℂ (P → V) where
  carrier := {a | (∀ p, B.projection p ∉ U → a p = 0) ∧
    (∀ p g, (a p,a (B.right p g)) ∈ A.relation g⁻¹) ∧
    ∀ p, B.projection p ∈ U →
      (fun z => a ((chartAt E p).symm z)) ∈ A.regular (chartAt E p p)}
  zero_mem' := ⟨fun _ _ => rfl, fun _ g => (A.relation g⁻¹).zero_mem,
    fun p _ => (A.regular (chartAt E p p)).zero_mem⟩
  add_mem' := by
    intro a b ha hb
    refine ⟨?_,fun p g => (A.relation g⁻¹).add_mem (ha.2.1 p g) (hb.2.1 p g),
      fun p hp => (A.regular (chartAt E p p)).add_mem (ha.2.2 p hp) (hb.2.2 p hp)⟩
    intro p hp
    change a p + b p = 0
    rw [ha.1 p hp, hb.1 p hp, add_zero]
  smul_mem' := by
    intro c a ha
    refine ⟨?_,fun p g => (A.relation g⁻¹).smul_mem c (ha.2.1 p g),
      fun p hp => (A.regular (chartAt E p p)).smul_mem c (ha.2.2 p hp)⟩
    intro p hp
    change c • a p = 0
    rw [ha.1 p hp, smul_zero]

private theorem near_projection {U : Opens S.carrier} {p : P} (hp : B.projection p ∈ U) :
    ∀ᶠ z in 𝓝 (chartAt E p p), B.projection ((chartAt E p).symm z) ∈ U := by
  let e := chartAt E p
  have he : p ∈ e.source := mem_chart_source _ _
  have ht : ContinuousAt (fun z => B.projection (e.symm z)) (e p) :=
    B.smooth.continuous.continuousAt.comp (e.symm.continuousAt (e.map_source he))
  have hmem : B.projection (e.symm (e p)) ∈ U := by
    rw [e.left_inv he]
    exact hp
  exact ht (U.isOpen.mem_nhds hmem)

/-- Restriction followed by the zero-extension convention. -/
def restrict (A : SectionRule G E V) {U W' : Opens S.carrier} (i : U ≤ W') :
    Sec B A W' →ₗ[ℂ] Sec B A U where
  toFun a := ⟨fun p => if B.projection p ∈ U then a.val p else 0, by
    refine ⟨?_,?_,?_⟩
    · intro p hp
      exact ite_eq_right hp
    · intro p g
      change ((if B.projection p ∈ U then a.val p else 0),
        (if B.projection (B.right p g) ∈ U then a.val (B.right p g) else 0)) ∈
          A.relation g⁻¹
      rw [B.over p g]
      by_cases hp : B.projection p ∈ U
      · simp only [ite_eq_left hp]
        exact a.property.2.1 p g
      · simp only [ite_eq_right hp]
        exact (A.relation g⁻¹).zero_mem
    · intro p hp
      refine A.locality (chartAt E p p) (fun z => a.val ((chartAt E p).symm z)) _
        ?_ (a.property.2.2 p (i hp))
      filter_upwards [near_projection B hp] with z hz
      exact (ite_eq_left hz).symm⟩
  map_add' := by
    intro a b
    apply Subtype.ext
    funext p
    change (if B.projection p ∈ U then a.val p + b.val p else 0) =
      (if B.projection p ∈ U then a.val p else 0) +
      (if B.projection p ∈ U then b.val p else 0)
    by_cases hp : B.projection p ∈ U <;> simp [hp]
  map_smul' := by
    intro c a
    apply Subtype.ext
    funext p
    change (if B.projection p ∈ U then c • a.val p else 0) =
      c • (if B.projection p ∈ U then a.val p else 0)
    by_cases hp : B.projection p ∈ U <;> simp [hp]

theorem restrict_self (A : SectionRule G E V) (U : Opens S.carrier) (a : Sec B A U) :
    restrict B A (le_refl U) a = a := by
  apply Subtype.ext
  funext p
  change (if B.projection p ∈ U then a.val p else 0) = a.val p
  by_cases hp : B.projection p ∈ U
  · exact ite_eq_left hp
  · rw [ite_eq_right hp, a.property.1 p hp]

theorem restrict_comp (A : SectionRule G E V) {U U' U'' : Opens S.carrier}
    (i : U ≤ U') (j : U' ≤ U'') (a : Sec B A U'') :
    restrict B A i (restrict B A j a) = restrict B A (i.trans j) a := by
  apply Subtype.ext
  funext p
  change (if B.projection p ∈ U then
    (if B.projection p ∈ U' then a.val p else 0) else 0) =
    (if B.projection p ∈ U then a.val p else 0)
  by_cases hp : B.projection p ∈ U
  · simp [hp, i hp]
  · simp [hp]

/-- The sheaf gluing axiom with agreement on overlaps written pointwise. -/
theorem glue (A : SectionRule G E V) {ι : Type v} (U : Opens S.carrier)
    (O : ι → Opens S.carrier) (cover : ∀ s, s ∈ U ↔ ∃ i, s ∈ O i)
    (a : ∀ i, Sec B A (O i))
    (agree : ∀ i j p, B.projection p ∈ O i → B.projection p ∈ O j →
      (a i).val p = (a j).val p) :
    ∃! b : Sec B A U, ∀ i p, B.projection p ∈ O i → b.val p = (a i).val p := by
  let f : P → V := fun p => if hp : B.projection p ∈ U then
    (a (Classical.choose ((cover (B.projection p)).mp hp))).val p else 0
  have off (p : P) (hp : B.projection p ∉ U) : f p = 0 := by
    simp only [f, dite_eq_right hp]
  have eq (i : ι) (p : P) (hi : B.projection p ∈ O i) : f p = (a i).val p := by
    have hp := (cover (B.projection p)).mpr ⟨i,hi⟩
    dsimp only [f]
    rw [dite_eq_left hp]
    exact agree _ i p (Classical.choose_spec ((cover (B.projection p)).mp hp)) hi
  have hf : f ∈ Sec B A U := by
    refine ⟨off,?_,?_⟩
    · intro p g
      by_cases hp : B.projection p ∈ U
      · obtain ⟨i,hi⟩ := (cover (B.projection p)).mp hp
        have hr : B.projection (B.right p g) ∈ O i := by rw [B.over]; exact hi
        rw [eq i p hi, eq i (B.right p g) hr]
        exact (a i).property.2.1 p g
      · have hr : B.projection (B.right p g) ∉ U := by rw [B.over]; exact hp
        rw [off p hp, off (B.right p g) hr]
        exact (A.relation g⁻¹).zero_mem
    · intro p hp
      obtain ⟨i,hi⟩ := (cover (B.projection p)).mp hp
      refine A.locality (chartAt E p p) (fun z => (a i).val ((chartAt E p).symm z)) _
        ?_ ((a i).property.2.2 p hi)
      filter_upwards [near_projection B hi] with z hz
      exact (eq i _ hz).symm
  refine ⟨⟨f,hf⟩,eq,?_⟩
  intro b hb
  apply Subtype.ext
  funext p
  change b.val p = f p
  by_cases hp : B.projection p ∈ U
  · obtain ⟨i,hi⟩ := (cover (B.projection p)).mp hp
    exact (hb i p hi).trans (eq i p hi).symm
  · exact (b.property.1 p hp).trans (off p hp).symm

variable {A : SectionRule G E V} {C : SectionRule G E W} {L : V →ₗ[ℂ] W}

def induced (r : Respects A C L) (U : Opens S.carrier) :
    Sec B A U →ₗ[ℂ] Sec B C U where
  toFun a := ⟨fun p => L (a.val p), by
    refine ⟨?_,fun p g => r.transition g⁻¹ _ _ (a.property.2.1 p g),?_⟩
    · intro p hp
      change L (a.val p) = 0
      rw [a.property.1 p hp, map_zero]
    · intro p hp
      exact r.smooth (chartAt E p p) (fun z => a.val ((chartAt E p).symm z))
        (a.property.2.2 p hp)⟩
  map_add' := by
    intro a b
    apply Subtype.ext
    funext p
    exact map_add L (a.val p) (b.val p)
  map_smul' := by
    intro c a
    apply Subtype.ext
    funext p
    exact map_smul L c (a.val p)

/-- Naturality of a linear morphism of these sheaves on all open sets. -/
def Natural (T : ∀ U : Opens S.carrier, Sec B A U →ₗ[ℂ] Sec B C U) : Prop :=
  ∀ (U U' : Opens S.carrier) (i : U ≤ U') (a : Sec B A U'),
    restrict B C i (T U' a) = T U (restrict B A i a)

theorem induced_natural (r : Respects A C L) : Natural B (induced B r) := by
  intro U U' i a
  apply Subtype.ext
  funext p
  change (if B.projection p ∈ U then L (a.val p) else 0) =
    L (if B.projection p ∈ U then a.val p else 0)
  by_cases hp : B.projection p ∈ U <;> simp [hp]

/-- The fiber of an associated bundle in its equivariant-function
presentation on the actual principal torsor over s. -/
def Fiber (R : SectionRule G E V) (s : S.carrier) :
    Submodule ℂ ({p : P // B.projection p = s} → V) where
  carrier := {a | ∀ p g, (a p,a ⟨B.right p.val g,(B.over p.val g).trans p.property⟩) ∈
    R.relation g⁻¹}
  zero_mem' := fun _ g => (R.relation g⁻¹).zero_mem
  add_mem' := fun ha hb p g => (R.relation g⁻¹).add_mem (ha p g) (hb p g)
  smul_mem' := fun c _a ha p g => (R.relation g⁻¹).smul_mem c (ha p g)

def fiberValue {U : Opens S.carrier} (a : Sec B A U) (s : S.carrier) : Fiber B A s :=
  ⟨fun p => a.val p.val,fun p g => a.property.2.1 p.val g⟩

def onFibers (e : V ≃ₗ[ℂ] W)
    (he : ∀ g a b, (a,b) ∈ A.relation g ↔ (e a,e b) ∈ C.relation g)
    (s : S.carrier) : Fiber B A s ≃ₗ[ℂ] Fiber B C s where
  toFun a := ⟨fun p => e (a.val p),fun p g => (he g⁻¹ _ _).mp (a.property p g)⟩
  invFun b := ⟨fun p => e.symm (b.val p),by
    intro p g
    apply (he g⁻¹ _ _).mpr
    simp only [LinearEquiv.apply_symm_apply]
    exact b.property p g⟩
  left_inv := by
    intro a
    apply Subtype.ext
    funext p
    exact e.symm_apply_apply (a.val p)
  right_inv := by
    intro b
    apply Subtype.ext
    funext p
    exact e.apply_symm_apply (b.val p)
  map_add' := by
    intro a b
    apply Subtype.ext
    funext p
    exact map_add e (a.val p) (b.val p)
  map_smul' := by
    intro c a
    apply Subtype.ext
    funext p
    exact map_smul e c (a.val p)

end Sections

section AssociatedSpace

variable {S G : ComplexManifold.{u}} [Group G.carrier]
  {E P : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace P] [ChartedSpace E P] (B : SmoothPrincipal S G E P)

/-- The diagonal quotient defining X = P ×_G Y. -/
def pointRelation (Y : ComplexManifold.{u}) [MulAction G.carrier Y.carrier]
    (x z : P × Y.carrier) : Prop :=
  ∃ g : G.carrier, z = (B.right x.1 g,g⁻¹ • x.2)

/-- The corresponding quotient of vertical tangent vectors (0,v).
The last coordinate transforms by the differential of left translation. -/
def verticalRelation (Y : ComplexManifold.{u}) [MulAction G.carrier Y.carrier]
    (x z : P × Y.carrier × Y.model) : Prop :=
  ∃ g : G.carrier, z = (B.right x.1 g,g⁻¹ • x.2.1,
    leftDerivative G Y g⁻¹ x.2.1 x.2.2)

def associatedProjection (Y : ComplexManifold.{u}) [MulAction G.carrier Y.carrier] :
    Quot (pointRelation B Y) → S.carrier :=
  Quot.lift (fun x : P × Y.carrier => B.projection x.1) (by
    rintro x z ⟨g,rfl⟩
    exact (B.over x.1 g).symm)

def verticalProjection (Y : ComplexManifold.{u}) [MulAction G.carrier Y.carrier] :
    Quot (verticalRelation B Y) → Quot (pointRelation B Y) :=
  Quot.lift (fun x : P × Y.carrier × Y.model =>
    Quot.mk (pointRelation B Y) (x.1,x.2.1)) (by
      rintro x z ⟨g,rfl⟩
      exact Quot.sound ⟨g,rfl⟩)

variable {Y : ComplexManifold.{u}} [MulAction G.carrier Y.carrier]

/-- Descent of the invariant vertical field. Outside X over U the values
are given by the zero-extension convention for sections. -/
def descended {U : Opens S.carrier} (a : Sec B (fieldRule E G Y) U) :
    Quot (pointRelation B Y) → Quot (verticalRelation B Y) :=
  Quot.lift (fun x : P × Y.carrier =>
    Quot.mk (verticalRelation B Y) (x.1,x.2,(a.val x.1).val x.2)) (by
      rintro ⟨p,y⟩ z ⟨g,rfl⟩
      apply Quot.sound
      refine ⟨g,?_⟩
      exact congrArg (fun v : Y.model => (B.right p g,g⁻¹ • y,v))
        (a.property.2.1 p g y))

theorem descended_is_section {U : Opens S.carrier} (a : Sec B (fieldRule E G Y) U)
    (x : Quot (pointRelation B Y)) : verticalProjection B Y (descended B a x) = x := by
  induction x using Quot.inductionOn with
  | _ z => rfl

end AssociatedSpace

section Main

variable {S G Y : ComplexManifold.{u}} [Group G.carrier] [MulAction G.carrier Y.carrier]
  {E P : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace P] [ChartedSpace E P] (B : SmoothPrincipal S G E P)

abbrev tau (hg : ComplexGroup G) (h : HolAction G Y) :=
  induced B (tau_respects E hg h)

abbrev toEffective (h : HolAction G Y) := induced B (quotient_respects E h)

abbrev tauHat (hg : ComplexGroup G) (h : HolAction G Y) :=
  induced B (effective_respects E hg h)

/-- The actual formula for the descended vertical field of Lemma 2.28. -/
theorem tau_representative (hg : ComplexGroup G) (h : HolAction G Y)
    (U : Opens S.carrier) (a : Sec B (adjointRule E G) U) (p : P) (y : Y.carrier) :
    descended B (tau B hg h U a) (Quot.mk (pointRelation B Y) (p,y)) =
      Quot.mk (verticalRelation B Y) (p,y,(tau0 h (a.val p)).val y) := by
  rfl

/-- Smooth sections of the embedded invariant subbundle P ×_G ker(τ₀).
The ambient smooth section carries the induced subbundle regularity. -/
def nSections (h : HolAction G Y) (U : Opens S.carrier) :
    Submodule ℂ (Sec B (adjointRule E G) U) where
  carrier := {a | ∀ p, a.val p ∈ ineffective h}
  zero_mem' := fun _ => (ineffective h).zero_mem
  add_mem' := fun ha hb p => (ineffective h).add_mem (ha p) (hb p)
  smul_mem' := fun c _a ha p => (ineffective h).smul_mem c (ha p)

theorem restrict_nSections (h : HolAction G Y) {U U' : Opens S.carrier} (i : U ≤ U')
    {a : Sec B (adjointRule E G) U'} (ha : a ∈ nSections B h U') :
    restrict B (adjointRule E G) i a ∈ nSections B h U := by
  intro p
  change (if B.projection p ∈ U then a.val p else 0) ∈ ineffective h
  by_cases hp : B.projection p ∈ U
  · rw [ite_eq_left hp]
    exact ha p
  · rw [ite_eq_right hp]
    exact (ineffective h).zero_mem

theorem kernel_tau (hg : ComplexGroup G) (h : HolAction G Y) (U : Opens S.carrier) :
    LinearMap.ker (tau B hg h U) = nSections B h U := by
  apply Submodule.ext
  intro a
  rw [LinearMap.mem_ker]
  constructor
  · intro he p
    exact congrArg (fun b : Sec B (fieldRule E G Y) U => b.val p) he
  · intro ha
    apply Subtype.ext
    funext p
    exact ha p

theorem kernel_toEffective (h : HolAction G Y) (U : Opens S.carrier) :
    LinearMap.ker (toEffective B h U) = nSections B h U := by
  apply Submodule.ext
  intro a
  rw [LinearMap.mem_ker]
  constructor
  · intro he p
    apply (quotient_zero_iff h (a.val p)).mp
    exact congrArg (fun b : Sec B (effectiveRule E h) U => b.val p) he
  · intro ha
    apply Subtype.ext
    funext p
    exact (quotient_zero_iff h (a.val p)).mpr (ha p)

/-- The quotient projection on the actual associated fibers. -/
def fiberProjection (h : HolAction G Y) (s : S.carrier) :
    Fiber B (adjointRule E G) s →ₗ[ℂ] Fiber B (effectiveRule E h) s where
  toFun a := ⟨fun p => quotientMap h (a.val p),fun p g =>
    (quotient_respects E h).transition g⁻¹ _ _ (a.property p g)⟩
  map_add' := by
    intro a b
    apply Subtype.ext
    funext p
    exact map_add (quotientMap h) (a.val p) (b.val p)
  map_smul' := by
    intro c a
    apply Subtype.ext
    funext p
    exact map_smul (quotientMap h) c (a.val p)

theorem fiberProjection_value (h : HolAction G Y) {U : Opens S.carrier}
    (a : Sec B (adjointRule E G) U) (s : S.carrier) :
    fiberProjection B h s (fiberValue B a s) =
      fiberValue B (toEffective B h U a) s := by
  rfl

/-- In a principal frame, lift the effective value at the identity label,
then transport that lift by the adjoint action. This proves surjectivity
on each fiber without assuming an equivariant splitting of the Lie algebra. -/
theorem fiberProjection_surjective (hg : ComplexGroup G) (h : HolAction G Y)
    (s : S.carrier) : Function.Surjective (fiberProjection B h s) := by
  intro a
  let moveP (p : {p : P // B.projection p = s}) (g : G.carrier) :
      {p : P // B.projection p = s} :=
    ⟨B.right p.val g,(B.over p.val g).trans p.property⟩
  let k (p : {p : P // B.projection p = s}) := ((B.triv s) p.val).2
  let originP (p : {p : P // B.projection p = s}) := moveP p (k p)⁻¹
  have hk (p : {p : P // B.projection p = s}) (g : G.carrier) :
      k (moveP p g) = k p * g := by
    have hp : p.val ∈ (B.triv s).source := by
      rw [(B.triv s).source_eq]
      change B.projection p.val ∈ (B.triv s).baseSet
      rw [p.property]
      exact B.covers s
    exact B.label s p.val hp g
  have horigin (p : {p : P // B.projection p = s}) (g : G.carrier) :
      originP (moveP p g) = originP p := by
    apply Subtype.ext
    change B.right (B.right p.val g) (k (moveP p g))⁻¹ = B.right p.val (k p)⁻¹
    rw [hk p g, mul_inv_rev, B.assoc, ← mul_assoc, mul_inv_cancel, one_mul]
  have hback (p : {p : P // B.projection p = s}) : moveP (originP p) (k p) = p := by
    apply Subtype.ext
    change B.right (B.right p.val (k p)⁻¹) (k p) = p.val
    rw [B.assoc, inv_mul_cancel, B.unit]
  let rep : Effective h → G.model := fun v => Classical.choose ((ineffective h).mkQ_surjective v)
  have hrep (v : Effective h) : quotientMap h (rep v) = v :=
    Classical.choose_spec ((ineffective h).mkQ_surjective v)
  let f (p : {p : P // B.projection p = s}) :=
    adjoint G (k p)⁻¹ (rep (a.val (originP p)))
  have hf : f ∈ Fiber B (adjointRule E G) s := by
    intro p g
    refine (graphImage_iff (LinearMap.id : G.model →ₗ[ℂ] G.model)
      (adjoint G g⁻¹) (f p) (f (moveP p g))).mpr ⟨f p,rfl,?_⟩
    change adjoint G g⁻¹ (adjoint G (k p)⁻¹ (rep (a.val (originP p)))) =
      adjoint G (k (moveP p g))⁻¹ (rep (a.val (originP (moveP p g))))
    rw [hk p g, mul_inv_rev, horigin p g, adjoint_mul hg]
  refine ⟨⟨f,hf⟩,?_⟩
  apply Subtype.ext
  funext p
  have hr : (a.val (originP p),a.val (moveP (originP p) (k p))) ∈
      graphImage (quotientMap h) (adjoint G (k p)⁻¹) :=
    a.property (originP p) (k p)
  rw [hback p] at hr
  change quotientMap h (adjoint G (k p)⁻¹ (rep (a.val (originP p)))) = a.val p
  apply quotient_transition hg h (k p)⁻¹ (rep (a.val (originP p))) (a.val p)
  rw [hrep]
  exact hr

/-- The canonical fiber quotient, including identification of its kernel
with the ineffective subbundle and compatibility with the quotient map. -/
def IsFiberQuotient (h : HolAction G Y) (s : S.carrier) : Prop :=
  (∀ a : Fiber B (adjointRule E G) s,
    a ∈ LinearMap.ker (fiberProjection B h s) ↔ ∀ p, a.val p ∈ ineffective h) ∧
  ∃ e : (Fiber B (adjointRule E G) s ⧸ LinearMap.ker (fiberProjection B h s)) ≃ₗ[ℂ]
      Fiber B (effectiveRule E h) s,
    ∀ a : Fiber B (adjointRule E G) s,
      e ((LinearMap.ker (fiberProjection B h s)).mkQ a) = fiberProjection B h s a

theorem quotient_on_fiber (hg : ComplexGroup G) (h : HolAction G Y) (s : S.carrier) :
    IsFiberQuotient B h s := by
  unfold IsFiberQuotient
  constructor
  · intro a
    rw [LinearMap.mem_ker]
    constructor
    · intro he p
      apply (quotient_zero_iff h (a.val p)).mp
      exact congrArg (fun b : Fiber B (effectiveRule E h) s => b.val p) he
    · intro ha
      apply Subtype.ext
      funext p
      exact (quotient_zero_iff h (a.val p)).mpr (ha p)
  · let q := fiberProjection B h s
    let T : (Fiber B (adjointRule E G) s ⧸ LinearMap.ker q) →ₗ[ℂ]
        Fiber B (effectiveRule E h) s :=
      (LinearMap.range q).subtype.comp q.quotKerEquivRange.toLinearMap
    have ht : Function.Bijective T := by
      constructor
      · intro a b he
        apply q.quotKerEquivRange.injective
        exact Subtype.ext he
      · intro b
        obtain ⟨a,ha⟩ := fiberProjection_surjective B hg h s b
        exact ⟨(LinearMap.ker q).mkQ a,ha⟩
    refine ⟨LinearEquiv.ofBijective T ht,?_⟩
    intro a
    rfl

theorem injective_tauHat (hg : ComplexGroup G) (h : HolAction G Y) (U : Opens S.carrier) :
    Function.Injective (tauHat B hg h U) := by
  intro a b he
  apply Subtype.ext
  funext p
  apply tauHat0_injective h
  exact congrArg (fun w : Sec B (fieldRule E G Y) U => w.val p) he

/-- A smooth complex bundle isomorphism in principal frames. We give the
linear equivalence on every actual fiber and its action on sections. The
last clause tests both directions of smoothness on arbitrary parameter
charts, in arbitrary choices of principal frame along the parameter map.
In particular it applies to the product chart of a bundle trivialization. -/
def SmoothBundleIso (h : HolAction G Y)
    (T : ∀ U : Opens S.carrier,
      Sec B (effectiveRule E h) U →ₗ[ℂ] Sec B (fieldRule E G Y) U) : Prop :=
  ∃ F : ∀ s : S.carrier,
      Fiber B (effectiveRule E h) s ≃ₗ[ℂ] Fiber B (fieldRule E G Y) s,
    (∀ (s : S.carrier) (p : {p : P // B.projection p = s})
       (a : Fiber B (effectiveRule E h) s), (F s a).val p = tauHat0 h (a.val p)) ∧
    (∀ (U : Opens S.carrier) (a : Sec B (effectiveRule E h) U) (s : S.carrier),
      F s (fiberValue B a s) = fiberValue B (T U a) s) ∧
    ∀ (D : Type u) [NormedAddCommGroup D] [NormedSpace ℝ D]
      (x : D) (b : D → S.carrier) (p : ∀ z, {q : P // B.projection q = b z})
      (a : ∀ z, Fiber B (effectiveRule E h) (b z)),
      (fun z => (a z).val (p z)) ∈ smoothCoordinates (Effective h) x ↔
      (fun z => (F (b z) (a z)).val (p z)) ∈ smoothFields Y x

theorem bundle_iso (hg : ComplexGroup G) (h : HolAction G Y)
    (hb : Function.Bijective (tauHat0 h)) : SmoothBundleIso B h (tauHat B hg h) := by
  let e := LinearEquiv.ofBijective (tauHat0 h) hb
  let F := onFibers B (A := effectiveRule E h) (C := fieldRule E G Y) e
    (fun g a b => effective_transition_iff hg h g a b)
  refine ⟨F,?_,?_,?_⟩
  · intro s p a
    rfl
  · intro U a s
    rfl
  · intro D nD sD x b p a
    let c : D → Effective h := fun z => (a z).val (p z)
    change c ∈ smoothCoordinates (Effective h) x ↔
      (fun z => tauHat0 h (c z)) ∈ smoothFields Y x
    exact ⟨fun hc => smoothFields_of_coordinates (tauHat0 h) hc,
      fun hc => coordinates_of_smoothFields (tauHat0 h) hb.1 hc⟩

/-- The inverse constructed in each frame sends every smooth equivariant
family of fields to a smooth equivariant family in the effective Lie algebra. -/
theorem bijective_tauHat (hg : ComplexGroup G) (h : HolAction G Y)
    (hb : Function.Bijective (tauHat0 h)) (U : Opens S.carrier) :
    Function.Bijective (tauHat B hg h U) := by
  let e := LinearEquiv.ofBijective (tauHat0 h) hb
  have r : Respects (fieldRule E G Y) (effectiveRule E h) e.symm.toLinearMap := by
    constructor
    · intro g a b hab
      apply (effective_transition_iff hg h g _ _).mpr
      change (e (e.symm a),e (e.symm b)) ∈ pushRelation G Y g
      rw [e.apply_symm_apply, e.apply_symm_apply]
      exact hab
    · intro x a ha
      refine coordinates_of_smoothFields (tauHat0 h) hb.1
        (a := fun z => e.symm (a z)) (x := x) ?_
      change (fun z => e (e.symm (a z))) ∈ smoothFields Y x
      simp only [LinearEquiv.apply_symm_apply]
      exact ha
  refine ⟨injective_tauHat B hg h U,?_⟩
  intro b
  refine ⟨induced B r U b,?_⟩
  apply Subtype.ext
  funext p
  exact e.apply_symm_apply (b.val p)

/-- Lemma 2.28. The morphisms τ and τ̂ commute with restrictions on all
opens. The kernel consists exactly of smooth ineffective sections. The
quotient on fibers identifies the effective adjoint bundle with the
adjoint bundle modulo its ineffective subbundle. The induced morphism is
injective. If τ̂₀ is an isomorphism, τ̂ is a smooth complex vector bundle
isomorphism and induces bijections on sections over every open. -/
theorem lemma228 (hg : ComplexGroup G) (h : HolAction G Y) :
    Natural B (tau B hg h) ∧
    (∀ U : Opens S.carrier, LinearMap.ker (tau B hg h U) = nSections B h U) ∧
    Natural B (toEffective B h) ∧
    (∀ U : Opens S.carrier, LinearMap.ker (toEffective B h U) = nSections B h U) ∧
    (∀ s : S.carrier, IsFiberQuotient B h s) ∧
    Natural B (tauHat B hg h) ∧
    (∀ U : Opens S.carrier,
      (tauHat B hg h U).comp (toEffective B h U) = tau B hg h U) ∧
    (∀ U : Opens S.carrier, Function.Injective (tauHat B hg h U)) ∧
    (Function.Bijective (tauHat0 h) →
      FiniteDimensional ℂ (H0 Y) ∧ SmoothBundleIso B h (tauHat B hg h) ∧
      ∀ U : Opens S.carrier, Function.Bijective (tauHat B hg h U)) := by
  refine ⟨induced_natural B (tau_respects E hg h),kernel_tau B hg h,
    induced_natural B (quotient_respects E h),kernel_toEffective B h,
    quotient_on_fiber B hg h,induced_natural B (effective_respects E hg h),
    ?_,injective_tauHat B hg h,?_⟩
  · intro U
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    funext p
    exact tauHat0_quotient h (a.val p)
  · intro hb
    exact ⟨Module.Finite.of_surjective (tauHat0 h) hb.2,
      bundle_iso B hg h hb,bijective_tauHat B hg h hb⟩

end Main

end NzLean.Arithmetic.AssociatedTau

end
