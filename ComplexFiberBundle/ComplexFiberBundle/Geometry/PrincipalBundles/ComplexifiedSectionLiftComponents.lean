import ComplexFiberBundle.Geometry.PrincipalBundles.PrincipalHorizontalLiftFormula
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace NzLean.DifferentialGeometry.ComplexifiedSectionLiftComponents

noncomputable section

open Filter Set
open scoped Manifold ContDiff Topology BigOperators
open NzLean.RelativelyKahlerFibrations.Lemma426
open NzLean.DifferentialGeometry.PrincipalHorizontalLiftFormula

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

/-
Li–Sheng, arXiv 2602.13838v3, Associated bundles, line 1009,
proof of lem:b_rel_holo_associated, used in Lemma 2.31.

We use the principal atlas and horizontal lift of PrincipalHorizontalLiftFormula.
The group parameter in the section frame below is the inverse of the paper's
parameter. We differentiate inversion at 1 to account for this convention.
The quotient in this frame is consequently (s,g,z) ↦ (s,g⁻¹ • z).

A complexified real vector is recorded by its real and imaginary parts.
The complex structure of the original tangent space acts separately from
the imaginary unit of the complexification. The two operations appear in
positive and barVec below. The functions a and b are the smooth coefficient
functions specified in princ_conn_local and the sentence following it.
-/

section DifferentialCalculus

variable {D E F W M N Q Z : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace M] [ChartedSpace D M]
  [TopologicalSpace N] [ChartedSpace E N]
  [TopologicalSpace Q] [ChartedSpace F Q]
  [TopologicalSpace Z] [ChartedSpace W Z]

private theorem identityT (x : M) (v : D) :
    tangentD ℝ D D (id : M → M) x v = v := by
  unfold tangentD
  rw [mfderiv_id] <;> rfl

private theorem constantT (x : M) (y : N) (v : D) :
    tangentD ℝ D E (fun _ : M => y) x v = 0 := by
  unfold tangentD
  rw [mfderiv_const] <;> rfl

private theorem composeT {r : M → N} {f : N → Q} {x : M}
    (hr : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ r x)
    (hf : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f (r x)) (u : D) :
    tangentD ℝ D F (f ∘ r) x u =
      tangentD ℝ E F f (r x) (tangentD ℝ D E r x u) := by
  have dr := hr.mdifferentiableAt (by simp)
  have df := hf.mdifferentiableAt (by simp)
  have e := (df.hasMFDerivAt.comp x dr.hasMFDerivAt).mfderiv
  exact congrArg (fun l : D →L[ℝ] F => l u) e

private theorem pairRule (f : M × N → Q) (r : Z → M) (k : Z → N) (x : Z)
    (hf : ContMDiffAt ((𝓘(ℝ,D)).prod (𝓘(ℝ,E))) 𝓘(ℝ,F) ∞ f (r x,k x))
    (hr : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,D) ∞ r x)
    (hk : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,E) ∞ k x) (v : W) :
    tangentD ℝ W F (fun t => f (r t,k t)) x v =
      productD ℝ D E F f (r x) (k x)
        (tangentD ℝ W D r x v,tangentD ℝ W E k x v) := by
  have df := hf.mdifferentiableAt (by simp)
  have dr := hr.mdifferentiableAt (by simp)
  have dk := hk.mdifferentiableAt (by simp)
  have e := (df.hasMFDerivAt.comp x
    (dr.hasMFDerivAt.prodMk dk.hasMFDerivAt)).mfderiv
  exact congrArg (fun l : W →L[ℝ] F => l v) e

private theorem productAxes (f : M × N → Q) (x : M) (y : N)
    (hf : ContMDiffAt ((𝓘(ℝ,D)).prod (𝓘(ℝ,E))) 𝓘(ℝ,F) ∞ f (x,y))
    (v : D) (w : E) :
    productD ℝ D E F f x y (v,w) =
      tangentD ℝ D F (fun t : M => f (t,y)) x v +
      tangentD ℝ E F (fun t : N => f (x,t)) y w := by
  have hx : tangentD ℝ D F (fun t : M => f (t,y)) x v =
      productD ℝ D E F f x y (v,0) := by
    have e := pairRule f (id : M → M) (fun _ : M => y) x hf
      (by apply contMDiffAt_id) (by apply contMDiffAt_const) v
    rw [identityT, constantT] at e
    exact e
  have hy : tangentD ℝ E F (fun t : N => f (x,t)) y w =
      productD ℝ D E F f x y (0,w) := by
    have e := pairRule f (fun _ : N => x) (id : N → N) y hf
      (by apply contMDiffAt_const) (by apply contMDiffAt_id) w
    rw [constantT, identityT] at e
    exact e
  rw [hx, hy, ← map_add, show (v,(0:E)) + (0,w) = (v,w) by simp]

end DifferentialCalculus

/-- Composition with the intermediate map and the source point specified. -/
private theorem pullContinuous {X D E : Type}
    [TopologicalSpace X] [TopologicalSpace D] [TopologicalSpace E]
    (x : X) (r : X → D) (f : D → E)
    (hr : ContinuousAt r x) (hf : ContinuousAt f (r x)) :
    ContinuousAt (fun t => f (r t)) x :=
  hf.comp hr

private theorem pullComplex {X D E : Type}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (x : X) (r : X → D) (f : D → E)
    (hr : ContDiffAt ℂ ∞ r x) (hf : ContDiffAt ℂ ∞ f (r x)) :
    ContDiffAt ℂ ∞ (fun t => f (r t)) x :=
  hf.comp x hr

section Inversion

variable {L H : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [Group H] [TopologicalSpace H] [ChartedSpace L H]

/-- Differentiate g * g⁻¹ = 1 using the two axes of multiplication at (1,1). -/
private theorem inverseT
    (hm : ContMDiff ((𝓘(ℝ,L)).prod (𝓘(ℝ,L))) 𝓘(ℝ,L) ∞
      (fun p : H × H => p.1 * p.2))
    (hi : ContMDiff 𝓘(ℝ,L) 𝓘(ℝ,L) ∞ (fun g : H => g⁻¹)) (v : L) :
    tangentD ℝ L L (fun g : H => g⁻¹) (1:H) v = -v := by
  let m : H × H → H := fun p => p.1 * p.2
  have e := pairRule m (id : H → H) (fun g : H => g⁻¹) (1:H)
    (hm _) (by apply contMDiffAt_id) (hi 1) v
  have hc : (fun g : H => m (id g,g⁻¹)) = (fun _ : H => (1:H)) := by
    funext g
    simp [m]
  have hx : (fun g : H => m (g,1)) = id := by
    funext g
    simp [m]
  have hy : (fun g : H => m (1,g)) = id := by
    funext g
    simp [m]
  rw [hc, constantT, identityT, inv_one] at e
  change (0:L) = productD ℝ L L L m (1:H) 1
    (v,tangentD ℝ L L (fun g : H => g⁻¹) (1:H) v) at e
  rw [productAxes m (1:H) 1 (hm (1,1)), hx, hy] at e
  simp only [identityT] at e
  have hz : (0:L) = v + -v := by simp
  exact add_left_cancel (e.symm.trans hz)

private theorem inverseChartContinuous {X : Type} [TopologicalSpace X]
    (hi : ContMDiff 𝓘(ℝ,L) 𝓘(ℝ,L) ∞ (fun g : H => g⁻¹))
    (k : OpenPartialHomeomorph H L) (r : X → L) (x : X)
    (hr : ContinuousAt r x) (hk : r x ∈ k.target) :
    ContinuousAt (fun t => (k.symm (r t))⁻¹) x := by
  have hc := pullContinuous x r (fun a : L => k.symm a) hr
    (k.symm.continuousAt hk)
  exact pullContinuous x (fun t : X => k.symm (r t)) (fun g : H => g⁻¹)
    hc (hi (k.symm (r x))).continuousAt

end Inversion

section CoordinateMaps

variable {H Y L V : Type} [Group H] [TopologicalSpace H]
  [TopologicalSpace Y] [TopologicalSpace L] [TopologicalSpace V]
  [MulAction H Y]

/-- The actual inverse action in group and fiber coordinates. -/
def inverseAction (k : OpenPartialHomeomorph H L) (d : OpenPartialHomeomorph Y V)
    (p : L × V) : V := d ((k.symm p.1)⁻¹ • d.symm p.2)

/-- Coordinate representative of the quotient in the inverse group parameter. -/
def quotientCoords {B : Type} (k : OpenPartialHomeomorph H L)
    (d : OpenPartialHomeomorph Y V) (p : B × L × V) : B × V :=
  (p.1,inverseAction k d p.2)

end CoordinateMaps

section PrincipalFrame

variable {B L T S H P : Type}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup L] [NormedSpace ℝ L]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℝ,B) ∞ S]
  [Group H] [TopologicalSpace H] [ChartedSpace L H] [IsManifold 𝓘(ℝ,L) ∞ H]
  [TopologicalSpace P] [ChartedSpace T P] [IsManifold 𝓘(ℝ,T) ∞ P]

variable (π : PrincipalAtlas ℝ B L T S H P)

def sectionFrame (u : B → P) (r : B × H) : P := π.act (u r.1,r.2⁻¹)

/-- The group coordinate of a tangent vector relative to the section.
The reversed subtraction accounts for the inverse parameter. -/
def groupRate (A : P → T →L[ℝ] L) (h : P → B →L[ℝ] T)
    (σ : S → P) (c : OpenPartialHomeomorph S B) (x : B) : B →L[ℝ] L :=
  (A (σ (c.symm x))).comp
    (tangentD ℝ B T (σ ∘ c.symm) x -
      (h (σ (c.symm x))).comp (tangentD ℝ B B c.symm x))

private theorem frameDerivative
    (hm : ContMDiff ((𝓘(ℝ,L)).prod (𝓘(ℝ,L))) 𝓘(ℝ,L) ∞
      (fun p : H × H => p.1 * p.2))
    (hi : ContMDiff 𝓘(ℝ,L) 𝓘(ℝ,L) ∞ (fun g : H => g⁻¹))
    (u : B → P) (x : B) (hu : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,T) ∞ u x)
    (v : B) (ξ : L) :
    productD ℝ B L T (sectionFrame π u) x (1:H) (v,ξ) =
      tangentD ℝ B T u x v - fundamental π (u x) ξ := by
  have hp : ContMDiffAt ((𝓘(ℝ,B)).prod (𝓘(ℝ,L))) 𝓘(ℝ,B) ∞
      (Prod.fst : B × H → B) (x,1) := by
    apply contMDiffAt_fst
  have hg : ContMDiffAt ((𝓘(ℝ,B)).prod (𝓘(ℝ,L))) 𝓘(ℝ,L) ∞
      (Prod.snd : B × H → H) (x,1) := by
    apply contMDiffAt_snd
  have hf : ContMDiffAt ((𝓘(ℝ,B)).prod (𝓘(ℝ,L))) 𝓘(ℝ,T) ∞
      (sectionFrame π u) (x,1) :=
    (π.regularAct (u x,(1:H)⁻¹)).comp (x,(1:H))
      ((hu.comp (x,(1:H)) hp).prodMk ((hi 1).comp (x,(1:H)) hg))
  have ex : (fun t : B => sectionFrame π u (t,1)) = u := by
    funext t
    change π.act (u t,(1:H)⁻¹) = u t
    rw [inv_one, π.rightOne]
  have eg := pairRule π.act (fun _ : H => u x) (fun g : H => g⁻¹) (1:H)
    (π.regularAct _) (by apply contMDiffAt_const) (hi 1) ξ
  rw [constantT, inv_one, inverseT hm hi ξ] at eg
  rw [productAxes π.act (u x) (1:H) (π.regularAct (u x,1)),
    map_zero, zero_add, map_neg] at eg
  rw [productAxes (sectionFrame π u) x (1:H) hf, ex]
  change tangentD ℝ B T u x v +
    tangentD ℝ L T (fun g : H => π.act (u x,g⁻¹)) (1:H) ξ = _
  rw [eg, sub_eq_add_neg] <;> rfl

/-- The velocity used in the coordinate differential is precisely the unique
one whose section-frame differential gives the principal horizontal lift. -/
private theorem rateCharacterization
    (hm : ContMDiff ((𝓘(ℝ,L)).prod (𝓘(ℝ,L))) 𝓘(ℝ,L) ∞
      (fun p : H × H => p.1 * p.2))
    (hi : ContMDiff 𝓘(ℝ,L) 𝓘(ℝ,L) ∞ (fun g : H => g⁻¹))
    (A : P → T →L[ℝ] L) (h : P → B →L[ℝ] T)
    (hrepro : ∀ p ξ, A p (fundamental π p ξ) = ξ)
    (hh : IsHorizontalLift π A h) (hsplit : SectionIdentity π A h)
    (U : Set S) (σ : S → P) (c : OpenPartialHomeomorph S B)
    (ho : IsOpen U)
    (hs : ∀ s ∈ U, π.proj (σ s) = s ∧ ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,T) ∞ σ s)
    (x : B) (hx : c.symm x ∈ U)
    (hc : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ c.symm x) (v : B) (ξ : L) :
    productD ℝ B L T (sectionFrame π (σ ∘ c.symm)) x (1:H) (v,ξ) =
      h (σ (c.symm x)) (tangentD ℝ B B c.symm x v) ↔
      ξ = groupRate A h σ c x v := by
  have hu := (hs (c.symm x) hx).2.comp x hc
  have chain := composeT hc (hs (c.symm x) hx).2 v
  have e := hsplit U σ ho hs (c.symm x) hx (1:H) (tangentD ℝ B B c.symm x v)
  have hone : (fun p : P => π.act (p,1)) = id := funext π.rightOne
  unfold rightD at e
  rw [π.rightOne (σ (c.symm x)), hone, identityT, ← chain] at e
  rw [frameDerivative π hm hi (σ ∘ c.symm) x hu v ξ]
  change (tangentD ℝ B T (σ ∘ c.symm) x v - fundamental π (σ (c.symm x)) ξ =
      h (σ (c.symm x)) (tangentD ℝ B B c.symm x v)) ↔
    ξ = A (σ (c.symm x)) (tangentD ℝ B T (σ ∘ c.symm) x v -
      h (σ (c.symm x)) (tangentD ℝ B B c.symm x v))
  constructor
  · intro eq
    rw [← eq, sub_sub_cancel, hrepro]
  · intro eq
    rw [eq, map_sub, (hh (σ (c.symm x)) _).2, sub_zero]
    exact e.symm

variable {Y V : Type} [TopologicalSpace Y] [TopologicalSpace V] [MulAction H Y]

/-- The associated quotient of the principal atlas generated by
(p g,y) ∼ (p,g • y). -/
def associatedClass (p : P × Y) :=
  Quot.mk (fun a b : P × Y => ∃ g : H, a.1 = π.act (b.1,g) ∧ b.2 = g • a.2) p

theorem quotientRelation (p : P) (g : H) (y : Y) :
    associatedClass π (π.act (p,g),y) = associatedClass π (p,g • y) := by
  apply Quot.sound
  exact ⟨g,rfl,rfl⟩

/-- Equality of the quotient representative and its section-coordinate
representative on a neighborhood, as required when differentiating. -/
def QuotientGerm (σ : S → P) (c : OpenPartialHomeomorph S B)
    (k : OpenPartialHomeomorph H L) (d : OpenPartialHomeomorph Y V)
    (x : B) (z : V) : Prop :=
  ∀ᶠ p : B × L × V in 𝓝 (x,k 1,z),
    associatedClass π (sectionFrame π (σ ∘ c.symm) (p.1,k.symm p.2.1),d.symm p.2.2) =
    associatedClass π (σ (c.symm (quotientCoords k d p).1),d.symm (quotientCoords k d p).2)

private theorem quotientGermProof
    (hi : ContMDiff 𝓘(ℝ,L) 𝓘(ℝ,L) ∞ (fun g : H => g⁻¹))
    (ha : Continuous (fun p : H × Y => p.1 • p.2))
    (σ : S → P) (c : OpenPartialHomeomorph S B)
    (k : OpenPartialHomeomorph H L) (d : OpenPartialHomeomorph Y V)
    (hk : (1:H) ∈ k.source) (x : B) (z : V) (hz : z ∈ d.target) :
    QuotientGerm π σ c k d x z := by
  have hp : ContinuousAt (fun p : B × L × V => p.2.1) (x,k 1,z) :=
    (continuous_fst.comp continuous_snd).continuousAt
  have hq : ContinuousAt (fun p : B × L × V => p.2.2) (x,k 1,z) :=
    (continuous_snd.comp continuous_snd).continuousAt
  have hg : ContinuousAt (fun p : B × L × V => (k.symm p.2.1)⁻¹) (x,k 1,z) :=
    inverseChartContinuous hi k (fun p : B × L × V => p.2.1)
      (x,k 1,z) hp (k.map_source hk)
  have hy : ContinuousAt (fun p : B × L × V => d.symm p.2.2) (x,k 1,z) :=
    pullContinuous (x,k 1,z) (fun p : B × L × V => p.2.2)
      (fun a : V => d.symm a) hq (d.symm.continuousAt hz)
  have ht : ContinuousAt (fun p : B × L × V => (k.symm p.2.1)⁻¹ • d.symm p.2.2)
      (x,k 1,z) :=
    pullContinuous (x,k 1,z)
      (fun p : B × L × V => ((k.symm p.2.1)⁻¹,d.symm p.2.2))
      (fun p : H × Y => p.1 • p.2) (hg.prodMk hy) ha.continuousAt
  have hm : (k.symm (k 1))⁻¹ • d.symm z ∈ d.source := by
    rw [k.left_inv hk, inv_one, one_smul]
    exact d.map_target hz
  have near : ∀ᶠ p : B × L × V in 𝓝 (x,k 1,z),
      (k.symm p.2.1)⁻¹ • d.symm p.2.2 ∈ d.source :=
    ht (d.open_source.mem_nhds hm)
  unfold QuotientGerm
  filter_upwards [near] with p hp'
  change associatedClass π (π.act (σ (c.symm p.1),(k.symm p.2.1)⁻¹),d.symm p.2.2) =
    associatedClass π (σ (c.symm p.1),d.symm (d ((k.symm p.2.1)⁻¹ • d.symm p.2.2)))
  rw [d.left_inv hp']
  exact quotientRelation π _ _ _

end PrincipalFrame

/-- Holomorphicity of the two group operations in complex charts. -/
def GroupCharts (L H : Type) [NormedAddCommGroup L] [NormedSpace ℂ L]
    [Group H] [TopologicalSpace H] [ChartedSpace L H] : Prop :=
  (∀ g h : H, ContDiffAt ℂ ∞ (fun p : L × L =>
    chartAt L (g*h) ((chartAt L g).symm p.1 * (chartAt L h).symm p.2))
    (chartAt L g g,chartAt L h h)) ∧
  ∀ g : H, ContDiffAt ℂ ∞ (fun t : L =>
    chartAt L (g⁻¹) (((chartAt L g).symm t)⁻¹)) (chartAt L g g)

/-- Joint holomorphicity of the action in its source and target charts. -/
def ActionCharts (L V H Y : Type)
    [NormedAddCommGroup L] [NormedSpace ℂ L]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [Group H] [TopologicalSpace H] [ChartedSpace L H]
    [TopologicalSpace Y] [ChartedSpace V Y] [MulAction H Y] : Prop :=
  Continuous (fun p : H × Y => p.1 • p.2) ∧
  ∀ (g : H) (y₀ y₁ : Y) (z : V), z ∈ (chartAt V y₀).target →
    g • (chartAt V y₀).symm z ∈ (chartAt V y₁).source →
    ContDiffAt ℂ ∞ (fun p : L × V =>
      chartAt V y₁ ((chartAt L g).symm p.1 • (chartAt V y₀).symm p.2))
      (chartAt L g g,z)

section HolomorphicAction

variable {L V H Y : Type}
  [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedSpace ℂ L]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [Group H] [TopologicalSpace H] [ChartedSpace L H]
  [TopologicalSpace Y] [ChartedSpace V Y] [MulAction H Y]

private theorem inverseActionSmooth
    (hi : ContMDiff 𝓘(ℝ,L) 𝓘(ℝ,L) ∞ (fun g : H => g⁻¹))
    (hg : GroupCharts L H) (ha : ActionCharts L V H Y)
    (y : Y) (z : V) (hz : z ∈ (chartAt V y).target) :
    ContDiffAt ℂ ∞ (inverseAction (chartAt L (1:H)) (chartAt V y))
      (chartAt L (1:H) 1,z) := by
  let k := chartAt L (1:H)
  let d := chartAt V y
  have hk : (1:H) ∈ k.source := mem_chart_source L _
  have hInv : ContDiffAt ℂ ∞ (fun t : L => k ((k.symm t)⁻¹)) (k 1) := by
    simpa only [k, inv_one] using hg.2 (1:H)
  have hy : (1:H) • d.symm z ∈ d.source := by
    rw [one_smul]
    exact d.map_target hz
  have hAct : ContDiffAt ℂ ∞ (fun p : L × V => d (k.symm p.1 • d.symm p.2))
      (k 1,z) := by
    exact ha.2 (1:H) y y z hz hy
  have hp : ContDiffAt ℂ ∞ (fun p : L × V => p.1) (k 1,z) :=
    (ContinuousLinearMap.fst ℂ L V).contDiff.contDiffAt
  have hq : ContDiffAt ℂ ∞ (fun p : L × V => p.2) (k 1,z) :=
    (ContinuousLinearMap.snd ℂ L V).contDiff.contDiffAt
  have hfirst : ContDiffAt ℂ ∞ (fun p : L × V => k ((k.symm p.1)⁻¹))
      (k 1,z) :=
    pullComplex (k 1,z) (fun p : L × V => p.1)
      (fun t : L => k ((k.symm t)⁻¹)) hp hInv
  have hpre : ContDiffAt ℂ ∞ (fun p : L × V => (k ((k.symm p.1)⁻¹),p.2))
      (k 1,z) := hfirst.prodMk hq
  have hAct' : ContDiffAt ℂ ∞ (fun p : L × V => d (k.symm p.1 • d.symm p.2))
      (k ((k.symm (k 1))⁻¹),z) := by
    rw [k.left_inv hk, inv_one]
    exact hAct
  have hcomp := pullComplex (k 1,z)
    (fun p : L × V => (k ((k.symm p.1)⁻¹),p.2))
    (fun p : L × V => d (k.symm p.1 • d.symm p.2)) hpre hAct'
  have hcont : ContinuousAt (fun p : L × V => (k.symm p.1)⁻¹) (k 1,z) :=
    inverseChartContinuous hi k (fun p : L × V => p.1)
      (k 1,z) hp.continuousAt (k.map_source hk)
  have hm : (k.symm (k 1))⁻¹ ∈ k.source := by
    rw [k.left_inv hk, inv_one]
    exact hk
  have near : ∀ᶠ p : L × V in 𝓝 (k 1,z), (k.symm p.1)⁻¹ ∈ k.source :=
    hcont (k.open_source.mem_nhds hm)
  change ContDiffAt ℂ ∞ (inverseAction k d) (k 1,z)
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [near] with p hp'
  simp only [inverseAction, k.left_inv hp']

end HolomorphicAction

section Complexification

variable {B V : Type}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]

/-- Conjugation of the scalar extension of a real tangent space. -/
def barVec {E : Type} [AddCommGroup E] (p : E × E) : E × E := (p.1,-p.2)

/-- The positive eigenspace projection v ↦ (v - i Jv)/2. -/
def positive (v : V) : V × V :=
  ((1/2 : ℝ) • v,-((1/2 : ℝ) • (Complex.I • v)))

theorem realDecomposition (v : V) :
    positive v + barVec (positive v) = (v,0) := by
  apply Prod.ext
  · change (1/2 : ℝ) • v + (1/2 : ℝ) • v = v
    rw [← add_smul, show (1/2 : ℝ) + 1/2 = 1 by norm_num, one_smul]
  · change -((1/2 : ℝ) • (Complex.I • v)) +
      -(-((1/2 : ℝ) • (Complex.I • v))) = 0
    simp

/-- The scalar extension of a real linear map, with the base and fiber
factors grouped separately. -/
def complexify (F : B →L[ℝ] (B × V)) (p : B × B) : (B × B) × (V × V) :=
  (((F p.1).1,(F p.2).1),((F p.1).2,(F p.2).2))

def barLift (p : (B × B) × (V × V)) : (B × B) × (V × V) :=
  (barVec p.1,barVec p.2)

private theorem barAdd (p q : V × V) : barVec (p+q) = barVec p + barVec q := by
  apply Prod.ext
  · rfl
  · change -(p.2 + q.2) = -p.2 + -q.2
    abel

private theorem barTwice (p : V × V) : barVec (barVec p) = p := by
  rcases p with ⟨a,b⟩
  simp [barVec]

private theorem barComplexify (F : B →L[ℝ] (B × V)) (p : B × B) :
    barLift (complexify F p) = complexify F (barVec p) := by
  change (((F p.1).1,-(F p.2).1),((F p.1).2,-(F p.2).2)) =
    (((F p.1).1,(F (-p.2)).1),((F p.1).2,(F (-p.2)).2))
  rw [map_neg] <;> rfl

/-- The two half-combinations of the actual real lifts. -/
private theorem splitDirections (F : B →L[ℝ] (B × V)) (v : B) (a b : V)
    (hx : F v = (v,a+b))
    (hy : F (Complex.I • v) = (Complex.I • v,Complex.I • a - Complex.I • b)) :
    complexify F (positive v) = (positive v,positive a + barVec (positive b)) ∧
    complexify F (barVec (positive v)) =
      (barVec (positive v),positive b + barVec (positive a)) ∧
    barLift (complexify F (positive v)) = complexify F (barVec (positive v)) := by
  let r : ℝ := 1/2
  have ex : F (r • v) = (r • v,r • a + r • b) := by
    rw [map_smul, hx]
    exact Prod.ext rfl (smul_add r a b)
  have ey : F (-(r • (Complex.I • v))) =
      (-(r • (Complex.I • v)),
       -(r • (Complex.I • a)) + -(-(r • (Complex.I • b)))) := by
    rw [map_neg, map_smul, hy]
    apply Prod.ext
    · rfl
    · change -(r • (Complex.I • a - Complex.I • b)) =
        -(r • (Complex.I • a)) + -(-(r • (Complex.I • b)))
      rw [smul_sub]
      abel
  have firstEq : complexify F (positive v) =
      (positive v,positive a + barVec (positive b)) := by
    change (((F (r • v)).1,(F (-(r • (Complex.I • v)))).1),
      ((F (r • v)).2,(F (-(r • (Complex.I • v)))).2)) = _
    rw [ex, ey] <;> rfl
  refine ⟨firstEq, ?_, barComplexify F _⟩
  rw [← barComplexify F (positive v), firstEq]
  change (barVec (positive v),barVec (positive a + barVec (positive b))) = _
  rw [barAdd, barTwice, add_comm (barVec (positive a))]

end Complexification

section SmoothPairs

variable {X V : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [IsScalarTower ℝ ℂ V]

private theorem smoothPositive {f : X → V} {x : X}
    (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fun t => positive (f t)) x := by
  have hr : ContDiffAt ℝ ∞ (fun _ : X => (1/2 : ℝ)) x := contDiffAt_const
  have hi : ContDiffAt ℝ ∞ (fun _ : X => Complex.I) x := contDiffAt_const
  exact (hr.smul hf).prodMk (hr.smul (hi.smul hf)).neg

private theorem smoothBar {f : X → V × V} {x : X}
    (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fun t => barVec (f t)) x := by
  have hp : ContDiffAt ℝ ∞ (fun p : V × V => p.1) (f x) :=
    (ContinuousLinearMap.fst ℝ V V).contDiff.contDiffAt
  have hq : ContDiffAt ℝ ∞ (fun p : V × V => p.2) (f x) :=
    (ContinuousLinearMap.snd ℝ V V).contDiff.contDiffAt
  exact (hp.comp x hf).prodMk (hq.comp x hf).neg

end SmoothPairs

section OrbitAndLift

variable {B L V H Y : Type}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedSpace ℂ L]
  [IsScalarTower ℝ ℂ L]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [IsScalarTower ℝ ℂ V]
  [Group H] [TopologicalSpace H] [TopologicalSpace Y] [MulAction H Y]

/-- The partial real differential of the inverse action in the group direction. -/
def tauReal (k : OpenPartialHomeomorph H L) (d : OpenPartialHomeomorph Y V)
    (z : V) : L →L[ℝ] V :=
  (fderiv ℝ (inverseAction k d) (k 1,z)).comp (ContinuousLinearMap.inl ℝ L V)

def tauZero (k : OpenPartialHomeomorph H L) (d : OpenPartialHomeomorph Y V)
    (z : V) (ξ : L) : V × V := positive (tauReal k d z ξ)

/-- Identification with the differential of the orbit map at the identity,
together with the decomposition into the two conjugate type projections. -/
def OrbitFormula (k : OpenPartialHomeomorph H L) (d : OpenPartialHomeomorph Y V)
    (z : V) : Prop :=
  ∀ ξ : L, tauReal k d z ξ =
      fderiv ℝ (fun t : L => d ((k.symm t)⁻¹ • d.symm z)) (k 1) ξ ∧
    tauZero k d z ξ + barVec (tauZero k d z ξ) = (tauReal k d z ξ,0)

private theorem orbitProof (k : OpenPartialHomeomorph H L)
    (d : OpenPartialHomeomorph Y V) (z : V)
    (hj : ContDiffAt ℂ ∞ (inverseAction k d) (k 1,z)) : OrbitFormula k d z := by
  have hr : ContDiffAt ℝ ∞ (inverseAction k d) (k 1,z) := hj.restrict_scalars ℝ
  have hd := hr.differentiableAt (by simp)
  have hid : HasFDerivAt (id : L → L) (ContinuousLinearMap.id ℝ L) (k 1) := by
    apply hasFDerivAt_id
  have hz : HasFDerivAt (fun _ : L => z) (0 : L →L[ℝ] V) (k 1) := by
    apply hasFDerivAt_const
  have e := (hd.hasFDerivAt.comp (k 1) (hid.prodMk hz)).fderiv
  intro ξ
  exact ⟨(DFunLike.congr_fun e ξ).symm,realDecomposition _⟩

/-- Holomorphicity supplies complex linearity of the real differential. -/
private theorem tauScalar (k : OpenPartialHomeomorph H L)
    (d : OpenPartialHomeomorph Y V) (z : V)
    (hj : ContDiffAt ℂ ∞ (inverseAction k d) (k 1,z)) (a : ℂ) (ξ : L) :
    tauReal k d z (a • ξ) = a • tauReal k d z ξ := by
  have hd := hj.differentiableAt (by simp)
  have e := (hd.hasFDerivAt.restrictScalars ℝ).fderiv
  change fderiv ℝ (inverseAction k d) (k 1,z) (a • ξ,0) =
    a • fderiv ℝ (inverseAction k d) (k 1,z) (ξ,0)
  rw [e]
  change fderiv ℂ (inverseAction k d) (k 1,z) (a • ξ,0) =
    a • fderiv ℂ (inverseAction k d) (k 1,z) (ξ,0)
  have hp : ((a • ξ,0) : L × V) = a • (ξ,(0:V)) := by
    change (a • ξ,(0:V)) = (a • ξ,a • (0:V))
    rw [smul_zero]
  rw [hp, map_smul]

/-- Smooth dependence of the orbit differential on the fiber point and
on a varying Lie algebra argument. -/
private theorem tauSmooth (k : OpenPartialHomeomorph H L)
    (d : OpenPartialHomeomorph Y V) (x : B) (z : V) (a : B → L)
    (hj : ContDiffAt ℂ ∞ (inverseAction k d) (k 1,z))
    (ha : ContDiffAt ℝ ∞ a x) :
    ContDiffAt ℝ ∞ (fun p : B × V => tauZero k d p.2 (a p.1)) (x,z) := by
  have hr : ContDiffAt ℝ ∞ (inverseAction k d) (k 1,z) := hj.restrict_scalars ℝ
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (inverseAction k d)) (k 1,z) :=
    hr.fderiv_right (by simp)
  have hp : ContDiffAt ℝ ∞ (fun p : B × V => p.1) (x,z) :=
    (ContinuousLinearMap.fst ℝ B V).contDiff.contDiffAt
  have hq : ContDiffAt ℝ ∞ (fun p : B × V => p.2) (x,z) :=
    (ContinuousLinearMap.snd ℝ B V).contDiff.contDiffAt
  have h₁ : ContDiffAt ℝ ∞ (fun p : B × V => (k 1,p.2)) (x,z) :=
    contDiffAt_const.prodMk hq
  have h₂ : ContDiffAt ℝ ∞ (fun p : B × V => (a p.1,(0:V))) (x,z) :=
    (ha.comp (x,z) hp).prodMk contDiffAt_const
  exact smoothPositive ((hd.comp (x,z) h₁).clm_apply h₂)

/-- Dq acting on the base velocity, the section-frame group velocity,
and the zero fiber velocity. -/
def realLift (R : B → B →L[ℝ] L) (k : OpenPartialHomeomorph H L)
    (d : OpenPartialHomeomorph Y V) (p : B × V) : B →L[ℝ] (B × V) :=
  (fderiv ℝ (quotientCoords (B := B) k d) (p.1,k 1,p.2)).comp
    ((ContinuousLinearMap.id ℝ B).prod ((R p.1).prod (0 : B →L[ℝ] V)))

private theorem evalLift (R : B → B →L[ℝ] L) (k : OpenPartialHomeomorph H L)
    (d : OpenPartialHomeomorph Y V) (p : B × V)
    (hd : DifferentiableAt ℝ (inverseAction k d) (k 1,p.2)) (v : B) :
    realLift R k d p v = (v,tauReal k d p.2 (R p.1 v)) := by
  let t : B × L × V := (p.1,k 1,p.2)
  let f := ContinuousLinearMap.fst ℝ B (L × V)
  let g := ContinuousLinearMap.snd ℝ B (L × V)
  have hf : HasFDerivAt (fun r : B × L × V => r.1) f t := f.hasFDerivAt
  have hg : HasFDerivAt (fun r : B × L × V => r.2) g t := g.hasFDerivAt
  have e := (hf.prodMk (hd.hasFDerivAt.comp t hg)).fderiv
  exact DFunLike.congr_fun e (v,R p.1 v,(0:V))

/-- Both component identities and conjugacy, with joint smoothness of the
complexified lifts and their displayed expressions on the product patch. -/
def ComponentFormulas (R : B → B →L[ℝ] L) (k : OpenPartialHomeomorph H L)
    (d : OpenPartialHomeomorph Y V) (W : Set B) (v : B) (a b : B → L) : Prop :=
  let D := W ×ˢ d.target
  let l (p : B × V) := complexify (realLift R k d p) (positive v)
  let m (p : B × V) := complexify (realLift R k d p) (barVec (positive v))
  let f (p : B × V) :=
    (positive v,tauZero k d p.2 (a p.1) + barVec (tauZero k d p.2 (b p.1)))
  let g (p : B × V) :=
    (barVec (positive v),tauZero k d p.2 (b p.1) + barVec (tauZero k d p.2 (a p.1)))
  (∀ p ∈ D, l p = f p ∧ m p = g p ∧ barLift (l p) = m p) ∧
    ContDiffOn ℝ ∞ l D ∧ ContDiffOn ℝ ∞ m D ∧
    ContDiffOn ℝ ∞ f D ∧ ContDiffOn ℝ ∞ g D

private theorem calculateComponents (R : B → B →L[ℝ] L)
    (k : OpenPartialHomeomorph H L) (d : OpenPartialHomeomorph Y V)
    (W : Set B) (v : B) (a b : B → L)
    (hj : ∀ z ∈ d.target, ContDiffAt ℂ ∞ (inverseAction k d) (k 1,z))
    (hs : ∀ x ∈ W, ContDiffAt ℝ ∞ a x ∧ ContDiffAt ℝ ∞ b x)
    (hdir : ∀ x ∈ W, R x v = a x + b x ∧
      R x (Complex.I • v) = Complex.I • a x - Complex.I • b x) :
    ComponentFormulas R k d W v a b := by
  let D := W ×ˢ d.target
  let l (p : B × V) := complexify (realLift R k d p) (positive v)
  let m (p : B × V) := complexify (realLift R k d p) (barVec (positive v))
  let f (p : B × V) :=
    (positive v,tauZero k d p.2 (a p.1) + barVec (tauZero k d p.2 (b p.1)))
  let g (p : B × V) :=
    (barVec (positive v),tauZero k d p.2 (b p.1) + barVec (tauZero k d p.2 (a p.1)))
  have point : ∀ p ∈ D, l p = f p ∧ m p = g p ∧ barLift (l p) = m p := by
    intro p hp
    have hJ := hj p.2 hp.2
    have hR : ContDiffAt ℝ ∞ (inverseAction k d) (k 1,p.2) := hJ.restrict_scalars ℝ
    have hd := hR.differentiableAt (by simp)
    obtain ⟨rx,ry⟩ := hdir p.1 hp.1
    have hx : realLift R k d p v =
        (v,tauReal k d p.2 (a p.1) + tauReal k d p.2 (b p.1)) := by
      rw [evalLift R k d p hd v, rx, map_add]
    have hy : realLift R k d p (Complex.I • v) =
        (Complex.I • v,Complex.I • tauReal k d p.2 (a p.1) -
          Complex.I • tauReal k d p.2 (b p.1)) := by
      rw [evalLift R k d p hd (Complex.I • v), ry, map_sub,
        tauScalar k d p.2 hJ Complex.I (a p.1),
        tauScalar k d p.2 hJ Complex.I (b p.1)]
    exact splitDirections (realLift R k d p) v
      (tauReal k d p.2 (a p.1)) (tauReal k d p.2 (b p.1)) hx hy
  have sf : ContDiffOn ℝ ∞ f D := by
    intro p hp
    have ha := tauSmooth k d p.1 p.2 a (hj p.2 hp.2) (hs p.1 hp.1).1
    have hb := tauSmooth k d p.1 p.2 b (hj p.2 hp.2) (hs p.1 hp.1).2
    have hc : ContDiffAt ℝ ∞ (fun _ : B × V => positive v) p := contDiffAt_const
    exact (hc.prodMk (ha.add (smoothBar hb))).contDiffWithinAt
  have sg : ContDiffOn ℝ ∞ g D := by
    intro p hp
    have ha := tauSmooth k d p.1 p.2 a (hj p.2 hp.2) (hs p.1 hp.1).1
    have hb := tauSmooth k d p.1 p.2 b (hj p.2 hp.2) (hs p.1 hp.1).2
    have hc : ContDiffAt ℝ ∞ (fun _ : B × V => barVec (positive v)) p :=
      contDiffAt_const
    exact (hc.prodMk (hb.add (smoothBar ha))).contDiffWithinAt
  have sl : ContDiffOn ℝ ∞ l D := by
    apply sf.congr
    intro p hp
    exact (point p hp).1
  have sm : ContDiffOn ℝ ∞ m D := by
    apply sg.congr
    intro p hp
    exact (point p hp).2.1
  exact ⟨point,sl,sm,sf,sg⟩

end OrbitAndLift

abbrev Coordinates (n : ℕ) := Fin n → ℂ

/-- The real x-coordinate direction. Its J-image is the y-coordinate direction. -/
def coordinateAxis {n : ℕ} (i : Fin n) : Coordinates n :=
  fun j => if j = i then 1 else 0

def patch {B S : Type} [TopologicalSpace B] [TopologicalSpace S]
    (U : Set S) (c : OpenPartialHomeomorph S B) : Set B :=
  c.target ∩ c.symm ⁻¹' U

/-- Evaluation of the expansion Aᵢ dsⁱ + Bᵢ d s̄ⁱ on a real vector. -/
def expansion {n : ℕ} {L : Type} [NormedAddCommGroup L] [NormedSpace ℂ L]
    (a b : Fin n → Coordinates n → L) (x v : Coordinates n) : L :=
  ∑ j : Fin n, (v j • a j x + starRingEnd ℂ (v j) • b j x)

private theorem expansionAxes {n : ℕ} {L : Type}
    [NormedAddCommGroup L] [NormedSpace ℂ L]
    (a b : Fin n → Coordinates n → L) (x : Coordinates n) (i : Fin n) :
    expansion a b x (coordinateAxis i) = a i x + b i x ∧
    expansion a b x (Complex.I • coordinateAxis i) =
      Complex.I • a i x - Complex.I • b i x := by
  constructor
  · unfold expansion
    rw [Finset.sum_eq_single i]
    · simp [coordinateAxis]
    · intro j _ hji
      simp [coordinateAxis, hji]
    · simp
  · unfold expansion
    rw [Finset.sum_eq_single i]
    · simp [coordinateAxis, Pi.smul_apply, smul_eq_mul, Complex.conj_I,
        neg_smul, sub_eq_add_neg]
    · intro j _ hji
      simp [coordinateAxis, Pi.smul_apply, hji]
    · simp

/-- The section-frame calculation in the proof of the associated-bundle
lemma. Here a i and b i are Aᵢ and Bᵢ in the chosen base chart. Every fiber
chart is allowed, and the smoothness assertions concern both variables jointly.
The frame differential and the quotient germ identify realLift with the
differential of q applied to (hᴬ,0). Its vertical part is the inverse-orbit
differential evaluated on the pulled-back principal connection form. -/
theorem conjugateVerticalComponents
    {n : ℕ} {L T V S H P Y : Type}
    [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedSpace ℂ L]
    [IsScalarTower ℝ ℂ L]
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V]
    [TopologicalSpace S] [ChartedSpace (Coordinates n) S]
    [IsManifold 𝓘(ℂ,Coordinates n) ∞ S] [IsManifold 𝓘(ℝ,Coordinates n) ∞ S]
    [Group H] [TopologicalSpace H] [ChartedSpace L H]
    [IsManifold 𝓘(ℂ,L) ∞ H] [IsManifold 𝓘(ℝ,L) ∞ H]
    [TopologicalSpace P] [ChartedSpace T P] [IsManifold 𝓘(ℝ,T) ∞ P]
    [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold 𝓘(ℂ,V) ∞ Y]
    [MulAction H Y]
    (π : PrincipalAtlas ℝ (Coordinates n) L T S H P)
    (hm : ContMDiff ((𝓘(ℝ,L)).prod (𝓘(ℝ,L))) 𝓘(ℝ,L) ∞
      (fun p : H × H => p.1 * p.2))
    (hi : ContMDiff 𝓘(ℝ,L) 𝓘(ℝ,L) ∞ (fun g : H => g⁻¹))
    (hg : GroupCharts L H) (ha : ActionCharts L V H Y)
    (A : P → T →L[ℝ] L) (hA : SmoothLieForm H A)
    (hrepro : ∀ (p : P) (ξ : L), A p (fundamental π p ξ) = ξ)
    (hequiv : ∀ (p : P) (g : H) (u : T),
      A (π.act (p,g)) (rightD π p g u) =
        tangentD ℝ L L (fun k : H => g⁻¹ * k * g) 1 (A p u))
    (U : Set S) (σ : S → P) (c : OpenPartialHomeomorph S (Coordinates n))
    (hU : IsOpen U)
    (hσ : ∀ s ∈ U, π.proj (σ s) = s ∧
      ContMDiffAt 𝓘(ℝ,Coordinates n) 𝓘(ℝ,T) ∞ σ s)
    (hc : (∀ s ∈ c.source,
      ContMDiffAt 𝓘(ℂ,Coordinates n) 𝓘(ℂ,Coordinates n) ∞ c s) ∧
      ∀ x ∈ c.target,
        ContMDiffAt 𝓘(ℂ,Coordinates n) 𝓘(ℂ,Coordinates n) ∞ c.symm x ∧
        ContMDiffAt 𝓘(ℝ,Coordinates n) 𝓘(ℝ,Coordinates n) ∞ c.symm x)
    (a b : Fin n → Coordinates n → L)
    (hsmooth : ∀ i : Fin n, ∀ x ∈ patch U c,
      ContDiffAt ℝ ∞ (a i) x ∧ ContDiffAt ℝ ∞ (b i) x)
    (hexp : ∀ x ∈ patch U c, ∀ v : Coordinates n,
      A (σ (c.symm x)) (tangentD ℝ (Coordinates n) T (σ ∘ c.symm) x v) =
        expansion a b x v) :
    (∃! h, IsHorizontalLift π A h) ∧
    ∀ h : P → Coordinates n →L[ℝ] T, IsHorizontalLift π A h →
      (∀ x ∈ patch U c, ∀ (v : Coordinates n) (ξ : L),
        productD ℝ (Coordinates n) L T (sectionFrame π (σ ∘ c.symm)) x (1:H) (v,ξ) =
          h (σ (c.symm x)) (tangentD ℝ (Coordinates n) (Coordinates n) c.symm x v) ↔
          ξ = groupRate A h σ c x v) ∧
      ∀ y : Y,
        (∀ x ∈ patch U c, ∀ z ∈ (chartAt V y).target,
          QuotientGerm π σ c (chartAt L (1:H)) (chartAt V y) x z ∧
          ∀ v : Coordinates n,
            realLift (groupRate A h σ c) (chartAt L (1:H)) (chartAt V y) (x,z) v =
              (v,tauReal (chartAt L (1:H)) (chartAt V y) z
                (A (σ (c.symm x)) (tangentD ℝ (Coordinates n) T (σ ∘ c.symm) x v)))) ∧
        (∀ z ∈ (chartAt V y).target,
          OrbitFormula (chartAt L (1:H)) (chartAt V y) z) ∧
        ∀ i : Fin n, ComponentFormulas (groupRate A h σ c)
          (chartAt L (1:H)) (chartAt V y) (patch U c) (coordinateAxis i) (a i) (b i) := by
  obtain ⟨unique,laws⟩ := smoothSectionFormula π hm hi A hA hrepro hequiv
  refine ⟨unique,?_⟩
  intro h hh
  have split := (laws h hh).1
  have rate (x : Coordinates n) (hx : x ∈ patch U c) (v : Coordinates n) :
      groupRate A h σ c x v = expansion a b x v := by
    change A (σ (c.symm x))
      (tangentD ℝ (Coordinates n) T (σ ∘ c.symm) x v -
       h (σ (c.symm x)) (tangentD ℝ (Coordinates n) (Coordinates n) c.symm x v)) = _
    rw [map_sub, (hh (σ (c.symm x)) _).2, sub_zero, hexp x hx v]
  refine ⟨?_,?_⟩
  · intro x hx v ξ
    exact rateCharacterization π hm hi A h hrepro hh split U σ c hU hσ
      x hx.2 (hc.2 x hx.1).2 v ξ
  · intro y
    have hj := inverseActionSmooth hi hg ha y
    refine ⟨?_,?_,?_⟩
    · intro x hx z hz
      refine ⟨quotientGermProof π hi ha.1 σ c (chartAt L (1:H)) (chartAt V y)
        (mem_chart_source L (1:H)) x z hz, ?_⟩
      intro v
      have hr : ContDiffAt ℝ ∞ (inverseAction (chartAt L (1:H)) (chartAt V y))
          (chartAt L (1:H) 1,z) := (hj z hz).restrict_scalars ℝ
      have e := evalLift (groupRate A h σ c) (chartAt L (1:H)) (chartAt V y)
        (x,z) (hr.differentiableAt (by simp)) v
      have eq : groupRate A h σ c x v =
          A (σ (c.symm x)) (tangentD ℝ (Coordinates n) T (σ ∘ c.symm) x v) :=
        (rate x hx v).trans (hexp x hx v).symm
      exact e.trans (congrArg (fun ξ : L =>
        (v,tauReal (chartAt L (1:H)) (chartAt V y) z ξ)) eq)
    · intro z hz
      exact orbitProof (chartAt L (1:H)) (chartAt V y) z (hj z hz)
    · intro i
      apply calculateComponents (groupRate A h σ c) (chartAt L (1:H))
        (chartAt V y) (patch U c) (coordinateAxis i) (a i) (b i) hj (hsmooth i)
      intro x hx
      rw [rate x hx (coordinateAxis i),rate x hx (Complex.I • coordinateAxis i)]
      exact expansionAxes a b x i

end

end NzLean.DifferentialGeometry.ComplexifiedSectionLiftComponents