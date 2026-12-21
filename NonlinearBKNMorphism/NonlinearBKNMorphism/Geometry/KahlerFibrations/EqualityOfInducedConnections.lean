import NonlinearBKNMorphism.Geometry.KahlerFibrations.TangentSymplecticConnection
import NonlinearBKNMorphism.Geometry.ParallelTransport.CompletenessOfAssociatedConnections

/-!
Li–Sheng, arXiv:2602.13838v3, §4, Lemma 4.26, line 1793,
`lem:connection_coincidence`.

H and J denote the paper's groups G and K. Their tangent models are
G and K respectively. We specify the global complexification by its
universal extension property for complex Lie groups, together with the
maximal compact subgroup condition and the infinitesimal real form.
This description allows disconnected groups.

The associated complex splitting is constructed by descent of the
principal horizontal lift. Its underlying real formula agrees with
Lemma 3.14. The mixed term of the coupling form vanishes on principal
horizontal vectors. Vertical positivity implies nondegeneracy, and
the intrinsic characterization of the imported orthogonal lift then
identifies the two complex splittings.

The parent corollary `cor:assoc_rel_kahler_fiberwise_holo` additionally
requires the relative holomorphicity of the associated connection from
`lem:b_rel_holo_associated`.
-/

namespace NzLean.RelativelyKahlerFibrations.Lemma426

noncomputable section

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

open Filter
open scoped Topology ContDiff Manifold
open NonlinearHodge
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.RelativeSymplectic

/-- The manifold differential in the tangent models. -/
def tangentD (𝕜 T F : Type) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup T] [NormedSpace 𝕜 T]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {M N : Type} [TopologicalSpace M] [ChartedSpace T M]
    [TopologicalSpace N] [ChartedSpace F N]
    (g : M → N) (x : M) : T →L[𝕜] F :=
  mfderiv 𝓘(𝕜,T) 𝓘(𝕜,F) g x

/-- The differential on the product manifold with its product model. -/
def productD (𝕜 T V F : Type) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup T] [NormedSpace 𝕜 T]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {M N Z : Type} [TopologicalSpace M] [ChartedSpace T M]
    [TopologicalSpace N] [ChartedSpace V N]
    [TopologicalSpace Z] [ChartedSpace F Z]
    (g : M × N → Z) (x : M) (y : N) : (T × V) →L[𝕜] F :=
  mfderiv ((𝓘(𝕜,T)).prod (𝓘(𝕜,V))) 𝓘(𝕜,F) g (x,y)

section Axes

variable {𝕜 T V F M N Z : Type} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup T] [NormedSpace 𝕜 T]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace M] [ChartedSpace T M]
  [TopologicalSpace N] [ChartedSpace V N]
  [TopologicalSpace Z] [ChartedSpace F Z]

private theorem firstAxis {g : M × N → Z} {x : M} {y : N}
    (hg : MDifferentiableAt ((𝓘(𝕜,T)).prod (𝓘(𝕜,V))) 𝓘(𝕜,F) g (x,y)) :
    MDifferentiableAt 𝓘(𝕜,T) 𝓘(𝕜,F) (fun s : M => g (s,y)) x ∧
    ∀ u : T, productD 𝕜 T V F g x y (u,0) =
      tangentD 𝕜 T F (fun s : M => g (s,y)) x u := by
  have hi : MDifferentiableAt 𝓘(𝕜,T) 𝓘(𝕜,T) (id : M → M) x := by
    apply mdifferentiableAt_id
  have hc : MDifferentiableAt 𝓘(𝕜,T) 𝓘(𝕜,V) (fun _ : M => y) x := by
    apply mdifferentiableAt_const
  have hd := hg.hasMFDerivAt.comp x (hi.hasMFDerivAt.prodMk hc.hasMFDerivAt)
  refine ⟨hd.mdifferentiableAt, ?_⟩
  intro u
  have he := hd.mfderiv
  simp only [mfderiv_id, mfderiv_const] at he
  exact (congrArg (fun L : T →L[𝕜] F => L u) he).symm

private theorem secondAxis {g : M × N → Z} {x : M} {y : N}
    (hg : MDifferentiableAt ((𝓘(𝕜,T)).prod (𝓘(𝕜,V))) 𝓘(𝕜,F) g (x,y)) :
    MDifferentiableAt 𝓘(𝕜,V) 𝓘(𝕜,F) (fun s : N => g (x,s)) y ∧
    ∀ v : V, productD 𝕜 T V F g x y (0,v) =
      tangentD 𝕜 V F (fun s : N => g (x,s)) y v := by
  have hc : MDifferentiableAt 𝓘(𝕜,V) 𝓘(𝕜,T) (fun _ : N => x) y := by
    apply mdifferentiableAt_const
  have hi : MDifferentiableAt 𝓘(𝕜,V) 𝓘(𝕜,V) (id : N → N) y := by
    apply mdifferentiableAt_id
  have hd := hg.hasMFDerivAt.comp y (hc.hasMFDerivAt.prodMk hi.hasMFDerivAt)
  refine ⟨hd.mdifferentiableAt, ?_⟩
  intro v
  have he := hd.mfderiv
  simp only [mfderiv_id, mfderiv_const] at he
  exact (congrArg (fun L : V →L[𝕜] F => L v) he).symm

end Axes

/-- A smooth tangent plot is locally the velocity of a smoothly
parameterized family of curves. -/
def TangentPlot (T W : Type)
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {M Z : Type} [TopologicalSpace M] [ChartedSpace T M]
    [TopologicalSpace Z] [ChartedSpace W Z]
    (a : Z) (p : Z → M) (v : Z → T) : Prop :=
  ∃ c : Z × ℝ → M,
    ContMDiffAt ((𝓘(ℝ,W)).prod (𝓘(ℝ,ℝ))) 𝓘(ℝ,T) ∞ c (a,0) ∧
    ∀ᶠ z in 𝓝 a,
      c (z,0) = p z ∧
      MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,T) (fun t : ℝ => c (z,t)) 0 ∧
      tangentD ℝ ℝ T (fun t : ℝ => c (z,t)) 0 1 = v z

/-- Smoothness of a lift on the pullback of the base tangent bundle,
tested on smooth plots of that pullback. -/
def SmoothLift (T B : Type)
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {M S : Type} [TopologicalSpace M] [ChartedSpace T M]
    [TopologicalSpace S] [ChartedSpace B S]
    (f : M → S) (l : M → B → T) : Prop :=
  ∀ (W Z : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace Z] [ChartedSpace W Z] [IsManifold 𝓘(ℝ,W) ∞ Z]
    (a : Z) (p : Z → M) (b : Z → B),
    ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,T) ∞ p a →
    TangentPlot B W a (f ∘ p) b →
    TangentPlot T W a p (fun z => l (p z) (b z))

/-- Smoothness of a vector-valued one-form in manifold coordinates. -/
def SmoothOne (T L : Type)
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {M : Type} [TopologicalSpace M] [ChartedSpace T M]
    (α : M → T → L) : Prop :=
  ∀ (x : M) (u : T),
    let ψ : T → M := (chartAt T x).symm
    ContDiffAt ℝ ∞ (fun z : T × T =>
      α (ψ z.1) (tangentD ℝ T T ψ z.1 z.2)) ((chartAt T x) x,u)

/-- A principal bundle with regular local product coordinates. Over ℂ
the principal trivializations are holomorphic. Over ℝ they are smooth.
The inverse group coordinate is τ. -/
structure PrincipalAtlas (𝕜 B L T S H P : Type)
    [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup B] [NormedSpace 𝕜 B]
    [NormedAddCommGroup L] [NormedSpace 𝕜 L]
    [NormedAddCommGroup T] [NormedSpace 𝕜 T]
    [TopologicalSpace S] [ChartedSpace B S]
    [Group H] [TopologicalSpace H] [ChartedSpace L H]
    [TopologicalSpace P] [ChartedSpace T P] where
  proj : P → S
  act : P × H → P
  regularProj : ContMDiff 𝓘(𝕜,T) 𝓘(𝕜,B) ∞ proj
  regularAct : ContMDiff ((𝓘(𝕜,T)).prod (𝓘(𝕜,L))) 𝓘(𝕜,T) ∞ act
  rightOne : ∀ p : P, act (p,1) = p
  rightMul : ∀ (p : P) (g h : H), act (act (p,g),h) = act (p,g*h)
  over : ∀ (p : P) (g : H), proj (act (p,g)) = proj p
  torsor : ∀ p p' : P, proj p = proj p' → ∃! g : H, act (p,g) = p'
  frames : ∀ s : S, ∃ (O : Set S) (σ : S → P) (τ : P → H),
    IsOpen O ∧ s ∈ O ∧
    (∀ z ∈ O, proj (σ z) = z ∧ ContMDiffAt 𝓘(𝕜,B) 𝓘(𝕜,T) ∞ σ z ∧
      ∀ g : H, τ (act (σ z,g)) = g) ∧
    ∀ p : P, proj p ∈ O → act (σ (proj p),τ p) = p ∧
      ContMDiffAt 𝓘(𝕜,T) 𝓘(𝕜,L) ∞ τ p

/-- The principal connection is given by the mutually inverse maps
u ↦ (Dπ u,A u) and (b,ξ) ↦ horizontal b + ξ#. Fundamental vectors
are derivatives of the actual right orbit maps. -/
structure PrincipalConnection {𝕜 B L T S H P : Type}
    [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup B] [NormedSpace 𝕜 B]
    [NormedAddCommGroup L] [NormedSpace 𝕜 L]
    [NormedAddCommGroup T] [NormedSpace 𝕜 T]
    [NormedSpace ℝ B] [NormedSpace ℝ L] [NormedSpace ℝ T]
    [TopologicalSpace S] [ChartedSpace B S]
    [Group H] [TopologicalSpace H] [ChartedSpace L H]
    [TopologicalSpace P] [ChartedSpace T P]
    (π : PrincipalAtlas 𝕜 B L T S H P) where
  horizontal : P → B →L[𝕜] T
  form : P → T →L[𝕜] L
  smoothHorizontal : SmoothLift T B π.proj (fun p b => horizontal p b)
  smoothForm : SmoothOne T L (fun p u => form p u)
  splits : ∀ (p : P) (b : B), tangentD 𝕜 T B π.proj p (horizontal p b) = b
  kills : ∀ (p : P) (b : B), form p (horizontal p b) = 0
  reproduces : ∀ (p : P) (ξ : L),
    form p (tangentD 𝕜 L T (fun g : H => π.act (p,g)) 1 ξ) = ξ
  decompose : ∀ (p : P) (u : T),
    horizontal p (tangentD 𝕜 T B π.proj p u) +
      tangentD 𝕜 L T (fun g : H => π.act (p,g)) 1 (form p u) = u
  invariant : ∀ (g : H) (p : P) (b : B),
    tangentD 𝕜 T T (fun t : P => π.act (t,g)) p (horizontal p b) =
      horizontal (π.act (p,g)) b
  formEquivariant : ∀ (g : H) (p : P) (u : T),
    form (π.act (p,g)) (tangentD 𝕜 T T (fun t : P => π.act (t,g)) p u) =
      tangentD 𝕜 L L (fun h : H => g⁻¹ * h * g) 1 (form p u)

section Forms

variable {T D V K M R Y : Type}
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [TopologicalSpace M] [ChartedSpace T M]
  [TopologicalSpace R] [ChartedSpace D R]
  [TopologicalSpace Y] [ChartedSpace V Y]

/-- A two-form evaluated in the coordinate frame centered at x. -/
def twoCoefficient (β : M → Form T) (x : M) (z u v : T) : ℝ :=
  let ψ : T → M := (chartAt T x).symm
  β (ψ z) (tangentD ℝ T T ψ z u) (tangentD ℝ T T ψ z v)

/-- Smoothness, alternation and closedness. The last equation gives
the cyclic coordinate formula for the exterior derivative. -/
def SmoothClosed (β : M → Form T) : Prop :=
  (∀ (x : M) (u : T), β x u u = 0) ∧
  (∀ (x : M) (u v : T), ContDiffAt ℝ ∞
    (fun z : T × T × T => twoCoefficient β x z.1 z.2.1 z.2.2)
      ((chartAt T x) x,u,v)) ∧
  ∀ (x : M) (u v w : T),
    let z := (chartAt T x) x
    fderiv ℝ (fun t => twoCoefficient β x t v w) z u +
    fderiv ℝ (fun t => twoCoefficient β x t w u) z v +
    fderiv ℝ (fun t => twoCoefficient β x t u v) z w = 0

/-- Directional derivative of a covector coefficient in the chart at x.
The final vector is fixed in that coordinate frame. -/
def coefficientDerivative (α : M → T → ℝ) (x : M) (u v : T) : ℝ :=
  let ψ : T → M := (chartAt T x).symm
  fderiv ℝ (fun z : T => α (ψ z) (tangentD ℝ T T ψ z v))
    ((chartAt T x) x) u

/-- The product coordinate derivative is the sum of its two partial
derivatives. -/
def productVariation (α : R × Y → D × V → ℝ) (r : R) (y : Y)
    (a b : D × V) : ℝ :=
  coefficientDerivative (fun s v => α (s,y) (v,b.2)) r a.1 b.1 +
  coefficientDerivative (fun z w => α (r,z) (b.1,w)) y a.2 b.2

/-- Exterior derivative of a one-form on the product. -/
def productExterior (α : R × Y → D × V → ℝ) (r : R) (y : Y)
    (a b : D × V) : ℝ :=
  productVariation α r y a b - productVariation α r y b a

/-- The coupling form pr_Y^*η − d⟨μ,A_K⟩ of Proposition 4.24. -/
def symplecticCoupling (AK : R → D →L[ℝ] K) (μ : Y → K →L[ℝ] ℝ)
    (η : Y → Form V) (r : R) (y : Y) (a b : D × V) : ℝ :=
  η y a.2 b.2 - productExterior
    (fun (z : R × Y) (v : D × V) => μ z.2 (AK z.1 v.1)) r y a b

private theorem coupling_vertical (AK : R → D →L[ℝ] K)
    (μ : Y → K →L[ℝ] ℝ) (η : Y → Form V)
    (r : R) (y : Y) (v w : V) :
    symplecticCoupling AK μ η r y (0,v) (0,w) = η y v w := by
  simp [symplecticCoupling, productExterior, productVariation, coefficientDerivative]

/-- For horizontal u the function z ↦ μ(z)(A_K(u)) vanishes
identically, so its derivative in the Y-direction vanishes. -/
private theorem coupling_mixed (AK : R → D →L[ℝ] K)
    (μ : Y → K →L[ℝ] ℝ) (η : Y → Form V)
    (r : R) (y : Y) (u : D) (hu : AK r u = 0) (w : V) :
    symplecticCoupling AK μ η r y (u,0) (0,w) = 0 := by
  simp [symplecticCoupling, productExterior, productVariation, coefficientDerivative, hu]

end Forms

local instance realModel (W : Type) [NormedAddCommGroup W] [NormedSpace ℂ W] :
    NormedSpace ℝ W := NormedSpace.restrictScalars ℝ ℂ W

local instance towerModel (W : Type) [NormedAddCommGroup W] [NormedSpace ℂ W] :
    IsScalarTower ℝ ℂ W :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

section ComplexDifferentials

variable {D U E R P X : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup U] [NormedSpace ℂ U]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace R] [ChartedSpace D R]
  [TopologicalSpace P] [ChartedSpace U P]
  [TopologicalSpace X] [ChartedSpace E X]

/-- The real differential of a holomorphic map has the same values
as its complex differential, by restriction of scalars in charts. -/
private theorem realChain {f : R → P} {g : P → X} {r : R}
    (hf : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,U) f r)
    (hg : MDifferentiableAt 𝓘(ℂ,U) 𝓘(ℂ,E) g (f r)) (u : D) :
    tangentD ℝ D E (g ∘ f) r u =
      tangentD ℂ U E g (f r) (tangentD ℝ D U f r u) := by
  have he : tangentD ℝ D E (g ∘ f) r =
      ((tangentD ℂ U E g (f r)).restrictScalars ℝ).comp
        (tangentD ℝ D U f r) := by
    unfold tangentD
    apply HasMFDerivAt.mfderiv
    refine HasMFDerivAt.comp r ?_ hf.hasMFDerivAt
    refine ⟨hg.hasMFDerivAt.1, ?_⟩
    exact hg.hasMFDerivAt.2.restrictScalars ℝ
  exact congrArg (fun L : D →L[ℝ] E => L u) he

private theorem underlyingDerivative {g : P → X} {p : P}
    (hg : MDifferentiableAt 𝓘(ℂ,U) 𝓘(ℂ,E) g p) (u : U) :
    tangentD ℝ U E g p u = tangentD ℂ U E g p u := by
  have hi : MDifferentiableAt 𝓘(ℝ,U) 𝓘(ℝ,U) (id : P → P) p := by
    apply mdifferentiableAt_id
  have h := realChain (f := (id : P → P)) (g := g) (r := p) hi hg u
  simp only [tangentD, mfderiv_id] at h
  exact h

end ComplexDifferentials

/-- The compact complexification description of a complex reductive
Lie group. The inclusion has maximal compact image. Every smooth
homomorphism from J into a finite-dimensional complex Lie group
extends uniquely to a holomorphic homomorphism from H.
The real tangent map identifies the Lie algebra of H with k ⊕ i k. -/
structure CompactLieInclusion (G K H J : Type)
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    [Group H] [TopologicalSpace H] [ChartedSpace G H]
    [Group J] [TopologicalSpace J] [ChartedSpace K J] where
  complexMul : MDifferentiable ((𝓘(ℂ,G)).prod (𝓘(ℂ,G))) 𝓘(ℂ,G)
    (fun z : H × H => z.1 * z.2)
  complexInv : MDifferentiable 𝓘(ℂ,G) 𝓘(ℂ,G) (fun g : H => g⁻¹)
  compact : IsCompact (Set.univ : Set J)
  realMul : ContMDiff ((𝓘(ℝ,K)).prod (𝓘(ℝ,K))) 𝓘(ℝ,K) ∞
    (fun z : J × J => z.1 * z.2)
  realInv : ContMDiff 𝓘(ℝ,K) 𝓘(ℝ,K) ∞ (fun g : J => g⁻¹)
  hom : J →* H
  injective : Function.Injective hom
  smooth : ContMDiff 𝓘(ℝ,K) 𝓘(ℝ,G) ∞ (fun g : J => hom g)
  realForm : Function.Bijective (fun z : K × K =>
    tangentD ℝ K G (fun g : J => hom g) 1 z.1 +
    Complex.I • tangentD ℝ K G (fun g : J => hom g) 1 z.2)
  maximalCompact : ∀ L : Subgroup H, IsCompact (L : Set H) →
    (∀ k : J, hom k ∈ L) → ∀ g : H, g ∈ L → ∃ k : J, hom k = g
  complexification : ∀ (Z : ComplexManifold.{0}) [Group Z.carrier],
    MDifferentiable ((𝓘(ℂ,Z.model)).prod (𝓘(ℂ,Z.model))) 𝓘(ℂ,Z.model)
      (fun z : Z.carrier × Z.carrier => z.1 * z.2) →
    MDifferentiable 𝓘(ℂ,Z.model) 𝓘(ℂ,Z.model) (fun z : Z.carrier => z⁻¹) →
    ∀ ρ : J →* Z.carrier,
      ContMDiff 𝓘(ℝ,K) 𝓘(ℝ,Z.model) ∞ (fun k : J => ρ k) →
      ∃! Φ : H →* Z.carrier,
        MDifferentiable 𝓘(ℂ,G) 𝓘(ℂ,Z.model) (fun g : H => Φ g) ∧
        ∀ k : J, Φ (hom k) = ρ k

section Geometry

variable {B G U S H P : Type}
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  [NormedAddCommGroup U] [NormedSpace ℂ U]
  [TopologicalSpace S] [ChartedSpace B S]
  [Group H] [TopologicalSpace H] [ChartedSpace G H]
  [TopologicalSpace P] [ChartedSpace U P]
  {K J : Type} [NormedAddCommGroup K] [NormedSpace ℝ K]
  [Group J] [TopologicalSpace J] [ChartedSpace K J]

/-- A principal J-subbundle of P over S. The inclusion is a smooth
embedding and intertwines the right actions. -/
structure ReductionAtlas (π : PrincipalAtlas ℂ B G U S H P)
    (C : CompactLieInclusion G K H J) (D R : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace R] [ChartedSpace D R] where
  bundle : PrincipalAtlas ℝ B K D S J R
  inc : R → P
  smooth : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,U) ∞ inc
  injective : Function.Injective inc
  immersion : ∀ r : R, Function.Injective (tangentD ℝ D U inc r)
  inducedTopology : ∀ O : Set R, IsOpen O ↔
    ∃ W : Set P, IsOpen W ∧ inc ⁻¹' W = O
  over : ∀ r : R, π.proj (inc r) = bundle.proj r
  intertwines : ∀ (r : R) (k : J), inc (bundle.act (r,k)) = π.act (inc r,C.hom k)

/-- The holomorphic associated quotient P ×_H Y. The orbit equation
fixes the convention [pg,y] = [p,gy]. Smooth local representatives
give the smooth quotient structure. -/
structure AssociatedQuotient (π : PrincipalAtlas ℂ B G U S H P)
    (V E Y X : Type)
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace Y] [ChartedSpace V Y]
    [TopologicalSpace X] [ChartedSpace E X] [MulAction H Y] where
  actionHol : MDifferentiable ((𝓘(ℂ,G)).prod (𝓘(ℂ,V))) 𝓘(ℂ,V)
    (fun z : H × Y => z.1 • z.2)
  f : X → S
  q : P × Y → X
  holF : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,B) f
  holQ : MDifferentiable ((𝓘(ℂ,U)).prod (𝓘(ℂ,V))) 𝓘(ℂ,E) q
  smoothQ : ContMDiff ((𝓘(ℝ,U)).prod (𝓘(ℝ,V))) 𝓘(ℝ,E) ∞ q
  over : ∀ (p : P) (y : Y), f (q (p,y)) = π.proj p
  orbits : ∀ (p : P) (y : Y) (p' : P) (y' : Y),
    q (p,y) = q (p',y') ↔ ∃ g : H, p' = π.act (p,g) ∧ y = g • y'
  sections : ∀ x : X, ∃ (p : X → P) (y : X → Y),
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,U) ∞ p x ∧
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ y x ∧
    ∀ᶠ z in 𝓝 x, q (p z,y z) = z

/-- The Hamiltonian Kähler fiber. The paper uses the infinitesimal
action of exp(−tξ), so the Hamiltonian identity has a positive sign
when written with the derivative of the ordinary left orbit map. -/
structure HamiltonianFiber (C : CompactLieInclusion G K H J)
    (V Y : Type) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [TopologicalSpace Y] [ChartedSpace V Y] [MulAction H Y] where
  form : Y → Form V
  smoothClosed : SmoothClosed form
  type11 : ∀ (y : Y) (u v : V),
    form y (Complex.I • u) (Complex.I • v) = form y u v
  positive : ∀ (y : Y) (u : V), u ≠ 0 → 0 < form y u (Complex.I • u)
  invariant : ∀ (k : J) (y : Y) (u v : V),
    form (C.hom k • y)
      (tangentD ℝ V V (fun z : Y => C.hom k • z) y u)
      (tangentD ℝ V V (fun z : Y => C.hom k • z) y v) = form y u v
  moment : Y → K →L[ℝ] ℝ
  smoothMoment : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,(K →L[ℝ] ℝ)) ∞ moment
  equivariant : ∀ (k : J) (y : Y) (ξ : K),
    moment (C.hom k • y) ξ =
      moment y (tangentD ℝ K K (fun h : J => k⁻¹ * h * k) 1 ξ)
  hamiltonian : ∀ (y : Y) (ξ : K) (w : V),
    tangentD ℝ V ℝ (fun z : Y => moment z ξ) y w =
      form y (tangentD ℝ K V (fun k : J => C.hom k • y) 1 ξ) w

variable {V E Y X : Type}
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace Y] [ChartedSpace V Y]
  [TopologicalSpace X] [ChartedSpace E X] [MulAction H Y]
  {D R : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace R] [ChartedSpace D R]
  {π : PrincipalAtlas ℂ B G U S H P}
  {C : CompactLieInclusion G K H J}

/-- A smooth closed real (1,1)-form positive on nonzero vertical
vectors of the associated fibration. -/
structure RelativeKahlerOn (Q : AssociatedQuotient π V E Y X) where
  form : X → Form E
  smoothClosed : SmoothClosed form
  type11 : ∀ (x : X) (u v : E),
    form x (Complex.I • u) (Complex.I • v) = form x u v
  positive : ∀ (x : X) (u : E),
    realProjection (E := E) (B := B) Q.f x u = 0 → u ≠ 0 →
      0 < form x u (Complex.I • u)

/-- The imported `Form E` is the continuous real bilinear form on E.
Unfolding vertical nondegeneracy gives precisely the radical condition
on ker Df. Complex linearity of Df keeps i u in that kernel, so the
positive pairing of u with i u eliminates every nonzero radical vector. -/
theorem RelativeKahlerOn.nondegenerate {Q : AssociatedQuotient π V E Y X}
    (omegaX : RelativeKahlerOn Q) (x : X) :
    VerticallyNondegenerate (realProjection (E := E) (B := B) Q.f x)
      (omegaX.form x) := by
  let β : E →L[ℝ] E →L[ℝ] ℝ := omegaX.form x
  change ∀ u : E, realProjection (E := E) (B := B) Q.f x u = 0 →
    (∀ v : E, realProjection (E := E) (B := B) Q.f x v = 0 → β u v = 0) → u = 0
  intro u hu orthogonal
  by_contra hne
  have hi : realProjection (E := E) (B := B) Q.f x (Complex.I • u) =
      Complex.I • realProjection (E := E) (B := B) Q.f x u :=
    (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,B) Q.f x).map_smul Complex.I u
  rw [hu, smul_zero] at hi
  exact (ne_of_gt (omegaX.positive x u hu hne)) (orthogonal (Complex.I • u) hi)

/-- The reduction condition on the principal connection forms. -/
def IsUnitary (i : ReductionAtlas π C D R) (A : PrincipalConnection π)
    (AK : PrincipalConnection i.bundle) : Prop :=
  ∀ (r : R) (u : D), A.form (i.inc r) (tangentD ℝ D U i.inc r u) =
    tangentD ℝ K G (fun k : J => C.hom k) 1 (AK.form r u)

/-- Unitarity identifies the two principal horizontal lifts. -/
private theorem horizontal_inclusion (i : ReductionAtlas π C D R)
    (A : PrincipalConnection π) (AK : PrincipalConnection i.bundle)
    (hA : IsUnitary i A AK) (r : R) (b : B) :
    tangentD ℝ D U i.inc r (AK.horizontal r b) = A.horizontal (i.inc r) b := by
  let u := AK.horizontal r b
  have hu : AK.form r u = 0 := AK.kills r b
  have e : π.proj ∘ i.inc = i.bundle.proj := funext i.over
  have hp : tangentD ℂ U B π.proj (i.inc r) (tangentD ℝ D U i.inc r u) = b := by
    have h := realChain (f := i.inc) (g := π.proj) (r := r)
      ((i.smooth r).mdifferentiableAt (by simp))
      ((π.regularProj (i.inc r)).mdifferentiableAt (by simp)) u
    rw [e] at h
    exact h.symm.trans (AK.splits r b)
  have hd := A.decompose (i.inc r) (tangentD ℝ D U i.inc r u)
  simp only [hp, hA r u, hu, map_zero, add_zero] at hd
  exact hd.symm

private theorem principalSlice (Q : AssociatedQuotient π V E Y X)
    (p : P) (y : Y) :
    MDifferentiableAt 𝓘(ℂ,U) 𝓘(ℂ,E) (fun t : P => Q.q (t,y)) p :=
  (firstAxis (Q.holQ (p,y))).1

private theorem fiberSlice (Q : AssociatedQuotient π V E Y X)
    (p : P) (y : Y) :
    MDifferentiableAt 𝓘(ℂ,V) 𝓘(ℂ,E) (fun t : Y => Q.q (p,t)) y :=
  (secondAxis (Q.holQ (p,y))).1

private theorem hasRepresentative (Q : AssociatedQuotient π V E Y X) (x : X) :
    ∃ z : P × Y, Q.q z = x := by
  obtain ⟨p,y,_,_,h⟩ := Q.sections x
  exact ⟨(p x,y x),h.self_of_nhds⟩

/-- Every associated point has a representative in the compact reduction. -/
private theorem reducedRepresentative (Q : AssociatedQuotient π V E Y X)
    (i : ReductionAtlas π C D R) (x : X) : ∃ r : R, ∃ y : Y, Q.q (i.inc r,y) = x := by
  obtain ⟨⟨p,y⟩,hq⟩ := hasRepresentative Q x
  obtain ⟨O,s,τ,_,ho,hs,_⟩ := i.bundle.frames (π.proj p)
  let r := s (π.proj p)
  have hp : π.proj (i.inc r) = π.proj p := (i.over r).trans (hs _ ho).1
  obtain ⟨g,hg,_⟩ := π.torsor (i.inc r) p hp
  exact ⟨r,g • y,((Q.orbits (i.inc r) (g • y) p y).mpr ⟨g,hg.symm,rfl⟩).trans hq⟩

/-- The restriction of the quotient to the reduction has exactly
the compact orbit relation. -/
theorem reduced_quotient_orbits (Q : AssociatedQuotient π V E Y X)
    (i : ReductionAtlas π C D R) (r r' : R) (y y' : Y) :
    Q.q (i.inc r,y) = Q.q (i.inc r',y') ↔
      ∃ k : J, r' = i.bundle.act (r,k) ∧ y = C.hom k • y' := by
  constructor
  · intro h
    have hb : i.bundle.proj r = i.bundle.proj r' := by
      have he := congrArg Q.f h
      simp only [Q.over, i.over] at he
      exact he
    obtain ⟨k,hk,_⟩ := i.bundle.torsor r r' hb
    obtain ⟨g,hg,hy⟩ := (Q.orbits (i.inc r) y (i.inc r') y').mp h
    obtain ⟨t,_,ht⟩ := π.torsor (i.inc r) (i.inc r')
      ((i.over r).trans (hb.trans (i.over r').symm))
    have hkg : C.hom k = g :=
      (ht (C.hom k) ((i.intertwines r k).symm.trans (congrArg i.inc hk))).trans
        (ht g hg.symm).symm
    refine ⟨k,hk.symm,?_⟩
    rw [hkg]
    exact hy
  · intro h
    obtain ⟨k,hk,hy⟩ := h
    exact (Q.orbits (i.inc r) y (i.inc r') y').mpr
      ⟨C.hom k,(congrArg i.inc hk).trans (i.intertwines r k),hy⟩

private theorem projectsThrough {f : X → S} {g : P → X} {l : P → S} {p : P}
    (hf : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,B) f (g p))
    (hg : MDifferentiableAt 𝓘(ℂ,U) 𝓘(ℂ,E) g p)
    (he : f ∘ g = l) (u : U) :
    realProjection (E := E) (B := B) f (g p) (tangentD ℂ U E g p u) =
      tangentD ℂ U B l p u := by
  calc
    _ = tangentD ℂ U B (f ∘ g) p u :=
      congrArg (fun L : U →L[ℂ] B => L u) (mfderiv_comp p hf hg).symm
    _ = _ := congrArg (fun k : P → S => tangentD ℂ U B k p u) he

/-- The complex-linear image of the principal horizontal lift. -/
def inFrame (Q : AssociatedQuotient π V E Y X) (A : PrincipalConnection π)
    (p : P) (y : Y) : B →ₗ[ℂ] E :=
  (tangentD ℂ U E (fun t : P => Q.q (t,y)) p).toLinearMap.comp
    (A.horizontal p).toLinearMap

/-- Descent follows from equivariance of the principal lift and
the orbit equation, independently of the symplectic form. -/
private theorem sameFrame (Q : AssociatedQuotient π V E Y X)
    (A : PrincipalConnection π) (p : P) (y : Y) (p' : P) (y' : Y)
    (he : Q.q (p,y) = Q.q (p',y')) (b : B) :
    inFrame Q A p y b = inFrame Q A p' y' b := by
  obtain ⟨g,hp,hy⟩ := (Q.orbits p y p' y').mp he
  subst p'
  subst y
  have hright := (firstAxis ((π.regularAct (p,g)).mdifferentiableAt (by simp))).1
  have eq : (fun t : P => Q.q (t,g • y')) =
      (fun t : P => Q.q (t,y')) ∘ (fun t : P => π.act (t,g)) := by
    funext t
    exact (Q.orbits t (g • y') (π.act (t,g)) y').mpr ⟨g,rfl,rfl⟩
  change tangentD ℂ U E (fun t : P => Q.q (t,g • y')) p (A.horizontal p b) =
    tangentD ℂ U E (fun t : P => Q.q (t,y')) (π.act (p,g))
      (A.horizontal (π.act (p,g)) b)
  rw [eq, ← A.invariant g p b]
  exact congrArg (fun L : U →L[ℂ] E => L (A.horizontal p b))
    (mfderiv_comp p (principalSlice Q (π.act (p,g)) y') hright)

/-- The associated splitting of the holomorphic tangent sequence.
The model-space map and its splitting identity are elaborated first,
then viewed in the native tangent spaces. -/
def associatedFamily (Q : AssociatedQuotient π V E Y X)
    (A : PrincipalConnection π) (x : X) :
    TangentSequence.HorizontalLift (E := E) (B := B) Q.f x := by
  let z := Classical.choose (hasRepresentative Q x)
  have hz : Q.q (z.1,z.2) = x := Classical.choose_spec (hasRepresentative Q x)
  let L : B →ₗ[ℂ] E := inFrame (B := B) (E := E) Q A z.1 z.2
  have hL : ∀ b : B, realProjection (E := E) (B := B) Q.f x (L b) = b := by
    intro b
    have hp := projectsThrough (E := E) (B := B) (U := U)
      (f := Q.f) (g := fun t : P => Q.q (t,z.2)) (l := π.proj) (p := z.1)
      (Q.holF (Q.q (z.1,z.2))) (principalSlice Q z.1 z.2)
      (funext (fun t => Q.over t z.2)) (A.horizontal z.1 b)
    exact (congrArg (fun t : X => realProjection (E := E) (B := B) Q.f t
      (L b)) hz.symm).trans (hp.trans (A.splits z.1 b))
  exact ⟨L,fun b => hL b⟩

/-- The associated splitting has the prescribed value at every
representative of every point of X. -/
theorem associated_on (Q : AssociatedQuotient π V E Y X)
    (A : PrincipalConnection π) (p : P) (y : Y) (b : B) :
    (associatedFamily Q A (Q.q (p,y))).val b =
      tangentD ℂ U E (fun t : P => Q.q (t,y)) p (A.horizontal p b) := by
  let z := Classical.choose (hasRepresentative Q (Q.q (p,y)))
  have hz : Q.q (z.1,z.2) = Q.q (p,y) :=
    Classical.choose_spec (hasRepresentative Q (Q.q (p,y)))
  have hs := sameFrame Q A z.1 z.2 p y hz b
  exact hs

/-- A smooth local representative lifts a plot of X to the principal
bundle and the fiber. Apply the smooth principal lift and compose its
velocity family with the smooth quotient, keeping the fiber point
fixed in the velocity parameter. -/
theorem associated_smooth (Q : AssociatedQuotient π V E Y X)
    (A : PrincipalConnection π) :
    SmoothLift E B Q.f (fun x b => (associatedFamily Q A x).val b) := by
  intro W Z iW sW tZ cZ mZ a x b hx hb
  obtain ⟨p₀,y₀,hp₀,hy₀,hrep⟩ := Q.sections (x a)
  let p : Z → P := p₀ ∘ x
  let y : Z → Y := y₀ ∘ x
  have hp : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,U) ∞ p a := hp₀.comp a hx
  have hy : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,V) ∞ y a := hy₀.comp a hx
  have near : ∀ᶠ z in 𝓝 a, Q.q (p z,y z) = x z :=
    (show Tendsto x (𝓝 a) (𝓝 (x a)) from hx.continuousAt).eventually hrep
  have hb' : TangentPlot B W a (π.proj ∘ p) b := by
    obtain ⟨s,hs,he⟩ := hb
    refine ⟨s,hs,?_⟩
    filter_upwards [he,near] with z hz hq
    exact ⟨hz.1.trans ((congrArg Q.f hq.symm).trans (Q.over (p z) (y z))),hz.2⟩
  obtain ⟨c,hc,hev⟩ := A.smoothHorizontal W Z a p b hp hb'
  refine ⟨fun z => Q.q (c z,y z.1),?_,?_⟩
  · have hfst : ContMDiff ((𝓘(ℝ,W)).prod (𝓘(ℝ,ℝ))) 𝓘(ℝ,W) ∞
        (Prod.fst : Z × ℝ → Z) := contMDiff_fst
    have hyfst := hy.comp (a,(0 : ℝ)) (hfst (a,0))
    have hpair := hc.prodMk hyfst
    have hcomp := (Q.smoothQ (c (a,0),y a)).comp (a,(0 : ℝ)) hpair
    exact hcomp
  · filter_upwards [hev,near] with z hv hq
    obtain ⟨hzero,hd,hvel⟩ := hv
    refine ⟨(congrArg (fun t : P => Q.q (t,y z)) hzero).trans hq,?_,?_⟩
    · have hslice := (firstAxis ((Q.smoothQ (c (z,0),y z)).mdifferentiableAt
        (by simp))).1
      have hcomp := hslice.comp (0 : ℝ) hd
      exact hcomp
    · have he := realChain (f := fun t : ℝ => c (z,t))
        (g := fun s : P => Q.q (s,y z)) (r := (0 : ℝ)) hd
        (principalSlice Q (c (z,0)) (y z)) (1 : ℝ)
      refine he.trans ?_
      change tangentD ℂ U E (fun s : P => Q.q (s,y z)) (c (z,0))
        (tangentD ℝ ℝ U (fun t : ℝ => c (z,t)) 0 1) =
        (associatedFamily Q A (x z)).val (b z)
      rw [hzero, hvel]
      exact (associated_on Q A (p z) (y z) (b z)).symm.trans
        (congrArg (fun t : X => (associatedFamily Q A t).val (b z)) hq)

/-- The smooth pure associated connection, with its underlying real
representative formula. -/
def smoothAssociated (Q : AssociatedQuotient π V E Y X)
    (A : PrincipalConnection π) :
    {L : (∀ x : X, TangentSequence.HorizontalLift (E := E) (B := B) Q.f x) //
      SmoothLift E B Q.f (fun x b => (L x).val b) ∧
      ∀ (p : P) (y : Y) (b : B), (L (Q.q (p,y))).val b =
        tangentD ℝ U E (fun t : P => Q.q (t,y)) p (A.horizontal p b)} := by
  refine ⟨associatedFamily Q A,associated_smooth Q A,?_⟩
  intro p y b
  exact (associated_on Q A p y b).trans
    (underlyingDerivative (principalSlice Q p y) (A.horizontal p b)).symm

/-- Compatibility with the real associated-connection construction
of Lemma 3.14 when the two presentations use the same quotient and
principal horizontal lift. -/
theorem agrees_with_lemma314
    [IsManifold 𝓘(ℝ,U) ∞ P] [IsManifold 𝓘(ℝ,E) ∞ X]
    (Q : AssociatedQuotient π V E Y X) (A : PrincipalConnection π)
    (D₀ : NzLean.HolomorphicConnections.Lemma314.SmoothPrincipal B G U S H P)
    (A₀ : NzLean.HolomorphicConnections.Lemma314.PrincipalForm D₀)
    (Q₀ : NzLean.HolomorphicConnections.Lemma314.Associated D₀ V E Y X)
    (hq : Q₀.q = Q.q)
    (hhor : ∀ (p : P) (b : B), A₀.horizontal p b = A.horizontal p b)
    (x : X) (b : B) :
    ((smoothAssociated Q A).val x).val b =
      (NzLean.HolomorphicConnections.Lemma314.associatedConnection A₀ Q₀).horizontal x b := by
  obtain ⟨⟨p,y⟩,he⟩ := hasRepresentative Q x
  subst x
  have h :
      (NzLean.HolomorphicConnections.Lemma314.associatedConnection A₀ Q₀).horizontal
        (Q₀.q (p,y)) b =
      tangentD ℝ U E (fun t : P => Q₀.q (t,y)) p (A₀.horizontal p b) :=
    NzLean.HolomorphicConnections.Lemma314.associatedConnection_at A₀ Q₀ p y b
  rw [hq, hhor p b] at h
  exact ((smoothAssociated Q A).property.2 p y b).trans h.symm

/-- The quotient map from P_K × Y. -/
def reducedMap (Q : AssociatedQuotient π V E Y X)
    (i : ReductionAtlas π C D R) : R × Y → X :=
  fun z => Q.q (i.inc z.1,z.2)

private theorem reduced_smooth (Q : AssociatedQuotient π V E Y X)
    (i : ReductionAtlas π C D R) :
    ContMDiff ((𝓘(ℝ,D)).prod (𝓘(ℝ,V))) 𝓘(ℝ,E) ∞ (reducedMap Q i) := by
  have h₁ : ContMDiff ((𝓘(ℝ,D)).prod (𝓘(ℝ,V))) 𝓘(ℝ,D) ∞
      (Prod.fst : R × Y → R) := contMDiff_fst
  have h₂ : ContMDiff ((𝓘(ℝ,D)).prod (𝓘(ℝ,V))) 𝓘(ℝ,V) ∞
      (Prod.snd : R × Y → Y) := contMDiff_snd
  intro z
  exact (Q.smoothQ (i.inc z.1,z.2)).comp z
    (((i.smooth z.1).comp z (h₁ z)).prodMk (h₂ z))

/-- The first axis of Dq differentiates the inclusion of the reduction
and then the principal-variable quotient map. -/
private theorem principal_axis (Q : AssociatedQuotient π V E Y X)
    (i : ReductionAtlas π C D R) (r : R) (y : Y) (u : D) :
    productD ℝ D V E (reducedMap Q i) r y (u,0) =
      tangentD ℂ U E (fun t : P => Q.q (t,y)) (i.inc r)
        (tangentD ℝ D U i.inc r u) := by
  have hq := (reduced_smooth Q i (r,y)).mdifferentiableAt (by simp)
  refine ((firstAxis hq).2 u).trans ?_
  exact realChain (f := i.inc) (g := fun t : P => Q.q (t,y)) (r := r)
    ((i.smooth r).mdifferentiableAt (by simp)) (principalSlice Q (i.inc r) y) u

/-- The second axis of Dq is the differential of the fiber inclusion. -/
private theorem fiber_axis (Q : AssociatedQuotient π V E Y X)
    (i : ReductionAtlas π C D R) (r : R) (y : Y) (v : V) :
    productD ℝ D V E (reducedMap Q i) r y (0,v) =
      tangentD ℂ V E (fun z : Y => Q.q (i.inc r,z)) y v := by
  have hq := (reduced_smooth Q i (r,y)).mdifferentiableAt (by simp)
  exact ((secondAxis hq).2 v).trans (underlyingDerivative (fiberSlice Q (i.inc r) y) v)

/-- The defining pullback equality q^*ω = pr_Y^*ω_Y − d⟨μ,A_K⟩
for the induced relatively Kähler form, on every pair of product
tangent vectors. -/
def IsInduced (Q : AssociatedQuotient π V E Y X)
    (i : ReductionAtlas π C D R) (AK : PrincipalConnection i.bundle)
    (M : HamiltonianFiber C V Y) (omegaX : RelativeKahlerOn Q) : Prop :=
  ∀ (r : R) (y : Y) (a b : D × V),
    omegaX.form (reducedMap Q i (r,y))
      (productD ℝ D V E (reducedMap Q i) r y a)
      (productD ℝ D V E (reducedMap Q i) r y b) =
    symplecticCoupling AK.form M.moment M.form r y a b

variable [FiniteDimensional ℝ V]

/-- The derivative of the fiber inclusion accounts for every vertical
vector. Pullback of the fiber form gives injectivity. The adapted
frame identifies the vertical space with the finite-dimensional fiber
model, so injectivity gives surjectivity. -/
private theorem vertical_range {f : X → S} {x : X}
    (a : TangentSequence.AdaptedChart (E := E) (B := B) f V)
    (hx : x ∈ a.chart.source) (F : V →L[ℂ] E)
    (into : ∀ v, realProjection (E := E) (B := B) f x (F v) = 0)
    (formX : Form E) (η : Form V)
    (pull : ∀ v w, formX (F v) (F w) = η v w)
    (nondeg : ∀ v, (∀ w, η v w = 0) → v = 0)
    (z : E) (hz : realProjection (E := E) (B := B) f x z = 0) :
    ∃ v : V, F v = z := by
  have inj : Function.Injective F := by
    intro v w he
    apply sub_eq_zero.mp
    apply nondeg
    intro t
    have zero : F (v - w) = 0 := by rw [map_sub, he, sub_self]
    rw [← pull (v - w) t, zero]
    simp
  let e := realTangentFrame a hx
  let L : V →ₗ[ℝ] V :=
    (LinearMap.snd ℝ B V).comp
      (e.toLinearEquiv.toLinearMap.comp (F.restrictScalars ℝ).toLinearMap)
  have first (v : V) : (e (F v)).1 = 0 :=
    (realTangentFrame_projects a hx (F v)).trans (into v)
  have hi : Function.Injective L := by
    intro u v he
    apply inj
    apply e.injective
    exact Prod.ext ((first u).trans (first v).symm) he
  have equiv : Function.Injective L ↔ Function.Surjective L := by
    apply LinearMap.injective_iff_surjective
  obtain ⟨v,hv⟩ := (equiv.mp hi) (e z).2
  refine ⟨v,e.injective ?_⟩
  exact Prod.ext ((first v).trans ((realTangentFrame_projects a hx z).trans hz).symm) hv

/-- Intrinsic characterization of the imported pure (1,0) lift.
Its values are definitionally those of the real orthogonal lift.
The forward direction uses the imported orthogonality theorem.
The reverse direction applies real uniqueness to the restriction of
scalars of the proposed complex splitting. This gives precisely the
orthogonal splitting specified in `eq:rel_kah_lift`. -/
theorem complexLift_eq_iff {f : X → S} {x : X}
    (a : TangentSequence.AdaptedChart (E := E) (B := B) f V)
    (hx : x ∈ a.chart.source) (formX : Form E)
    (nd : VerticallyNondegenerate (realProjection (E := E) (B := B) f x) formX)
    (h11 : ∀ u v : E, formX (Complex.I • u) (Complex.I • v) = formX u v)
    (σ : TangentSequence.HorizontalLift (E := E) (B := B) f x) :
    nativeComplexHorizontalLift a hx formX nd h11 = σ ↔
      ∀ (b : B) (v : E), realProjection (E := E) (B := B) f x v = 0 →
        formX (σ.val b) v = 0 := by
  constructor
  · intro he b v hv
    rw [← he]
    change formX ((nativeHorizontalLift a hx formX nd).val b) v = 0
    exact nativeHorizontalLift_orthogonal a hx formX nd b v hv
  · intro orthogonal
    let lin : B →ₗ[ℂ] E := σ.val
    let s : Splittings.Splitting (realProjection (E := E) (B := B) f x).toLinearMap :=
      ⟨lin.restrictScalars ℝ,fun b => σ.property b⟩
    have he : s = nativeHorizontalLift a hx formX nd :=
      nativeHorizontalLift_unique a hx formX nd s (fun b v hv => orthogonal b v hv)
    apply Subtype.ext
    apply LinearMap.ext
    intro b
    change (nativeHorizontalLift a hx formX nd).val b = s.val b
    rw [← he]

/-- The comparison at a compact representative. The vertical pairing
first gives the full vertical range. The mixed pairing then proves
orthogonality to every vertical vector. -/
private theorem compareAt (Q : AssociatedQuotient π V E Y X)
    (i : ReductionAtlas π C D R) (A : PrincipalConnection π)
    (AK : PrincipalConnection i.bundle) (hA : IsUnitary i A AK)
    (M : HamiltonianFiber C V Y) (omegaX : RelativeKahlerOn Q)
    (hInd : IsInduced Q i AK M omegaX) (r : R) (y : Y)
    (a : TangentSequence.AdaptedChart (E := E) (B := B) Q.f V)
    (ha : Q.q (i.inc r,y) ∈ a.chart.source) :
    nativeComplexHorizontalLift a ha (omegaX.form (Q.q (i.inc r,y)))
      (omegaX.nondegenerate (Q.q (i.inc r,y))) (omegaX.type11 (Q.q (i.inc r,y))) =
    associatedFamily Q A (Q.q (i.inc r,y)) := by
  let p := i.inc r
  let x := Q.q (p,y)
  let F : V →L[ℂ] E := tangentD ℂ V E (fun z : Y => Q.q (p,z)) y
  have pull (v w : V) : omegaX.form x (F v) (F w) = M.form y v w := by
    have h := (hInd r y (0,v) (0,w)).trans
      (coupling_vertical AK.form M.moment M.form r y v w)
    rw [fiber_axis Q i r y v, fiber_axis Q i r y w] at h
    exact h
  have into (v : V) : realProjection (E := E) (B := B) Q.f x (F v) = 0 := by
    have he : Q.f ∘ (fun z : Y => Q.q (p,z)) = fun _ : Y => π.proj p :=
      funext (Q.over p)
    have h := projectsThrough (E := E) (B := B) (U := V)
      (f := Q.f) (g := fun z : Y => Q.q (p,z))
      (l := fun _ : Y => π.proj p) (p := y)
      (Q.holF x) (fiberSlice Q p y) he v
    refine h.trans ?_
    simp only [tangentD, mfderiv_const] <;> rfl
  have nondeg (v : V) (h : ∀ w, M.form y v w = 0) : v = 0 := by
    by_contra hv
    exact (ne_of_gt (M.positive y v hv)) (h (Complex.I • v))
  refine (complexLift_eq_iff a ha (omegaX.form x) (omegaX.nondegenerate x)
    (omegaX.type11 x) (associatedFamily Q A x)).mpr ?_
  intro b t ht
  obtain ⟨w,hw⟩ := vertical_range a ha F into (omegaX.form x) (M.form y)
    pull nondeg t ht
  have hm := (hInd r y (AK.horizontal r b,0) (0,w)).trans
    (coupling_mixed AK.form M.moment M.form r y (AK.horizontal r b) (AK.kills r b) w)
  rw [principal_axis Q i r y (AK.horizontal r b),
    horizontal_inclusion i A AK hA r b, fiber_axis Q i r y w] at hm
  change omegaX.form x ((associatedFamily Q A (Q.q (p,y))).val b) t = 0
  rw [associated_on Q A p y b, ← hw]
  exact hm

end Geometry

local instance realFiniteModel (M : ComplexManifold.{0}) :
    FiniteDimensional ℝ M.model := FiniteDimensional.trans ℝ ℂ M.model

/-- Li–Sheng, Lemma 4.26. For a complex principal connection reducing
to A_K, the pure connection of the induced relatively Kähler form is
the smooth associated connection. The conclusion identifies the global
families of complex-linear splittings of the tangent projection.
The adapted charts expressing the native symplectic lift may be chosen
arbitrarily at each point of the holomorphic fiber bundle. -/
theorem connection_coincidence
    {S H P Y X : ComplexManifold.{0}}
    [Group H.carrier] [MulAction H.carrier Y.carrier]
    {K J D R : Type}
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [Group J] [TopologicalSpace J] [ChartedSpace K J]
    [T2Space J] [SecondCountableTopology J] [IsManifold 𝓘(ℝ,K) ∞ J]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [TopologicalSpace R] [ChartedSpace D R]
    [T2Space R] [SecondCountableTopology R] [IsManifold 𝓘(ℝ,D) ∞ R]
    (π : PrincipalAtlas ℂ S.model H.model P.model S.carrier H.carrier P.carrier)
    (C : CompactLieInclusion H.model K H.carrier J)
    (i : ReductionAtlas π C D R)
    (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (A : PrincipalConnection π) (AK : PrincipalConnection i.bundle)
    (hA : IsUnitary i A AK)
    (M : HamiltonianFiber C Y.model Y.carrier)
    (omegaX : RelativeKahlerOn Q) (hInd : IsInduced Q i AK M omegaX)
    (a : X.carrier → TangentSequence.AdaptedChart
      (E := X.model) (B := S.model) Q.f Y.model)
    (ha : ∀ x, x ∈ (a x).chart.source) :
    (fun x => nativeComplexHorizontalLift (a x) (ha x) (omegaX.form x)
      (omegaX.nondegenerate x) (omegaX.type11 x)) = (smoothAssociated Q A).val := by
  funext x
  obtain ⟨r,y,he⟩ := reducedRepresentative Q i x
  subst x
  exact compareAt Q i A AK hA M omegaX hInd r y
    (a (Q.q (i.inc r,y))) (ha (Q.q (i.inc r,y)))

end

end NzLean.RelativelyKahlerFibrations.Lemma426
