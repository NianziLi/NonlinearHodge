import NonlinearBKNMorphism.Geometry.HodgeVariation.SmoothChartPaths
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
The local marking argument in the proof of Theorem 6.32 of Nonlinear
harmonic bundles, source line 2851. Restricting a change of smooth
trivializations to a path gives a smooth isotopy of the markings.
-/

open Set Filter
open scoped Manifold ContDiff Topology

namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking

noncomputable section

abbrev Plane := ℝ × ℝ

/-- The two columns of the real derivative of a parametrization. -/
def columns {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (p : Plane → W) (z : Plane) : W × W :=
  (fderiv ℝ p z (1, 0), fderiv ℝ p z (0, 1))

def signedArea (v : Plane × Plane) : ℝ :=
  v.1.1 * v.2.2 - v.1.2 * v.2.1

/-- An orientation assigns a sign to the distinguished chart at each
point. On a neighborhood the signs agree under the Jacobian of the
coordinate change. -/
structure SurfaceOrientation (S : Type*) [TopologicalSpace S]
    [ChartedSpace Plane S] where
  sign : S → ℝ
  sign_unit : ∀ x, sign x = 1 ∨ sign x = -1
  compatible : ∀ x : S, ∀ᶠ y in 𝓝 x,
    y ∈ (chartAt Plane x).source ∧
    0 < sign x * sign y * signedArea
      (columns ((chartAt Plane x) ∘ (chartAt Plane y).symm) (chartAt Plane y y))

/-- Test a parametrized tangent pair in the chart at its base point. -/
def PositiveGerm {X W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace X] [ChartedSpace W X]
    (P : X → Set (W × W)) (p : Plane → X) : Prop :=
  columns (fun z => chartAt W (p 0) (p z)) 0 ∈ P (p 0)

section Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace Plane S]

def SurfaceOrientation.frames (o : SurfaceOrientation S) (x : S) : Set (Plane × Plane) :=
  {v | 0 < o.sign x * signedArea v}

/-- Orientation preservation is tested on the derivatives at zero of
smooth parametrizations. Singular pairs have zero signed area. -/
structure DirectDiffeo (o : SurfaceOrientation S) where
  e : S ≃ S
  smooth : ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ e
  inverse_smooth : ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ e.symm
  preserves : ∀ p : Plane → S,
    ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ p 0 →
    (PositiveGerm o.frames (fun z => e (p z)) ↔ PositiveGerm o.frames p)

/-- Joint smoothness in time and space, including the endpoints. -/
def SmoothOnCylinder (H : ℝ → S → S) : Prop :=
  ContMDiffOn ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, Plane))) 𝓘(ℝ, Plane) ∞
    (fun z : ℝ × S => H z.1 z.2) {z : ℝ × S | z.1 ∈ Icc (0 : ℝ) 1}

/-- Both the isotopy and its family of inverses are smooth on the
closed cylinder. Values at times outside the interval are unrestricted. -/
def SmoothlyIsotopic (o : SurfaceOrientation S) (a b : DirectDiffeo o) : Prop :=
  ∃ H : ℝ → DirectDiffeo o, H 0 = a ∧ H 1 = b ∧
    SmoothOnCylinder (fun t x => (H t).e x) ∧
    SmoothOnCylinder (fun t x => (H t).e.symm x)

def isotopyClass (o : SurfaceOrientation S) (a : DirectDiffeo o) :
    Quot (SmoothlyIsotopic o) :=
  Quot.mk (SmoothlyIsotopic o) a

end Surface

/-- A global smooth trivialization over `q`. The given fiber orientation
`P` records positive vertical tangent pairs in total-space chart coordinates.
The last field specifies its pullback on every smooth fiber parametrization. -/
structure SurfaceTrivialization (V W : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {B S E : Type*} [TopologicalSpace B] [ChartedSpace V B]
    [TopologicalSpace S] [ChartedSpace Plane S]
    [TopologicalSpace E] [ChartedSpace W E]
    [IsManifold 𝓘(ℝ, V) ∞ B] [IsManifold 𝓘(ℝ, Plane) ∞ S]
    [IsManifold 𝓘(ℝ, W) ∞ E]
    (q : E → B) (o : SurfaceOrientation S) (P : E → Set (W × W)) where
  e : (B × S) ≃ E
  over_base : ∀ z, q (e z) = z.1
  smooth : ContMDiff ((𝓘(ℝ, V)).prod (𝓘(ℝ, Plane))) 𝓘(ℝ, W) ∞ e
  inverse_smooth : ContMDiff 𝓘(ℝ, W) ((𝓘(ℝ, V)).prod (𝓘(ℝ, Plane))) ∞ e.symm
  preserves : ∀ (b : B) (p : Plane → S),
    ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ p 0 →
    (PositiveGerm P (fun z => e (b, p z)) ↔ PositiveGerm o.frames p)

section Changes

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {B S E : Type*} [TopologicalSpace B] [ChartedSpace V B]
  [TopologicalSpace S] [ChartedSpace Plane S]
  [TopologicalSpace E] [ChartedSpace W E]
  [IsManifold 𝓘(ℝ, V) ∞ B] [IsManifold 𝓘(ℝ, Plane) ∞ S]
  [IsManifold 𝓘(ℝ, W) ∞ E]
  {q : E → B} {o : SurfaceOrientation S} {P : E → Set (W × W)}

/-- Restrict the global equivalence to the actual fiber of `q`. -/
def onFiber (F : SurfaceTrivialization V W q o P) (b : B) :
    S ≃ {y : E // q y = b} where
  toFun x := ⟨F.e (b, x), F.over_base (b, x)⟩
  invFun y := (F.e.symm y.val).2
  left_inv := by
    intro x
    change (F.e.symm (F.e (b, x))).2 = x
    rw [F.e.symm_apply_apply]
  right_inv := by
    intro y
    apply Subtype.ext
    change F.e (b, (F.e.symm y.val).2) = y.val
    have h := F.over_base (F.e.symm y.val)
    rw [F.e.apply_symm_apply, y.property] at h
    have k : (b, (F.e.symm y.val).2) = F.e.symm y.val := Prod.ext h rfl
    rw [k, F.e.apply_symm_apply]

/-- The transition has the order G_b⁻¹ composed with F_b. -/
def transitionEquiv (F G : SurfaceTrivialization V W q o P) (b : B) : S ≃ S :=
  (onFiber F b).trans (onFiber G b).symm

theorem transition_over (F G : SurfaceTrivialization V W q o P) (b : B) (x : S) :
    G.e (b, transitionEquiv F G b x) = F.e (b, x) := by
  exact congrArg (fun y : {y : E // q y = b} => y.val)
    ((onFiber G b).apply_symm_apply (onFiber F b x))

private theorem smoothFamily (F G : SurfaceTrivialization V W q o P) :
    ContMDiff ((𝓘(ℝ, V)).prod (𝓘(ℝ, Plane))) 𝓘(ℝ, Plane) ∞
      (fun z : B × S => transitionEquiv F G z.1 z.2) := by
  have hs : ContMDiff ((𝓘(ℝ, V)).prod (𝓘(ℝ, Plane))) 𝓘(ℝ, Plane) ∞
      (fun z : B × S => z.2) := contMDiff_snd
  exact hs.comp (G.inverse_smooth.comp F.smooth)

private theorem smoothSlice (F G : SurfaceTrivialization V W q o P) (b : B) :
    ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ (transitionEquiv F G b) := by
  have hc : ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ, V) ∞ (fun _ : S => b) :=
    contMDiff_const
  have hi : ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ (fun x : S => x) :=
    contMDiff_id
  exact (smoothFamily F G).comp (hc.prodMk hi)

/-- Comparing the two pullbacks of the same positive vertical frames
proves that the change of coordinates preserves the surface orientation. -/
def transitionDiffeo (F G : SurfaceTrivialization V W q o P) (b : B) :
    DirectDiffeo o where
  e := transitionEquiv F G b
  smooth := smoothSlice F G b
  inverse_smooth := smoothSlice G F b
  preserves := by
    intro p hp
    have hp' : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞
        (fun z => transitionEquiv F G b (p z)) 0 :=
      (smoothSlice F G b (p 0)).comp 0 hp
    have hg := G.preserves b (fun z => transitionEquiv F G b (p z)) hp'
    have hfun : (fun z => G.e (b, transitionEquiv F G b (p z))) =
        (fun z => F.e (b, p z)) :=
      funext (fun z => transition_over F G b (p z))
    rw [hfun] at hg
    exact hg.symm.trans (F.preserves b p hp)

private theorem smoothAlong (F G : SurfaceTrivialization V W q o P)
    (γ : ℝ → B) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, V) ∞ γ (Icc (0 : ℝ) 1)) :
    SmoothOnCylinder (fun t x => transitionEquiv F G (γ t) x) := by
  unfold SmoothOnCylinder
  let s : Set (ℝ × S) := {z | z.1 ∈ Icc (0 : ℝ) 1}
  have ht : ContMDiffOn ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, Plane))) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × S => z.1) s := contMDiff_fst.contMDiffOn
  have hx : ContMDiffOn ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, Plane))) 𝓘(ℝ, Plane) ∞
      (fun z : ℝ × S => z.2) s := contMDiff_snd.contMDiffOn
  have hm : MapsTo (fun z : ℝ × S => z.1) s (Icc (0 : ℝ) 1) := by
    intro z hz
    exact hz
  have hbase := hγ.comp ht hm
  have hall : ContMDiffOn ((𝓘(ℝ, V)).prod (𝓘(ℝ, Plane))) 𝓘(ℝ, Plane) ∞
      (fun z : B × S => transitionEquiv F G z.1 z.2) Set.univ :=
    (smoothFamily F G).contMDiffOn
  exact hall.comp (hbase.prodMk hx) (by
    intro z _
    exact Set.mem_univ (γ z.1, z.2))

/-- Restriction to any smooth path gives a smooth oriented isotopy.
The neighborhood conclusion gives both an actual isotopy and equality
in the quotient, spelling out local constancy of the marking class.
Paths are represented by real functions with smoothness imposed on Icc.
No connectedness of the base is needed. -/
theorem transitionIsotopyAlongPaths [T2Space S] [CompactSpace S] [ConnectedSpace S]
    (F G : SurfaceTrivialization V W q o P)
    (_hq : ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, V) ∞ q) :
    (∀ γ : ℝ → B, ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, V) ∞ γ (Icc (0 : ℝ) 1) →
      SmoothlyIsotopic o (transitionDiffeo F G (γ 0)) (transitionDiffeo F G (γ 1))) ∧
    (∀ b : B, ∀ᶠ c in 𝓝 b,
      SmoothlyIsotopic o (transitionDiffeo F G b) (transitionDiffeo F G c) ∧
      isotopyClass o (transitionDiffeo F G b) = isotopyClass o (transitionDiffeo F G c)) := by
  have hpath (γ : ℝ → B)
      (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, V) ∞ γ (Icc (0 : ℝ) 1)) :
      SmoothlyIsotopic o (transitionDiffeo F G (γ 0)) (transitionDiffeo F G (γ 1)) :=
    ⟨fun t => transitionDiffeo F G (γ t), rfl, rfl,
      smoothAlong F G γ hγ, smoothAlong G F γ hγ⟩
  refine ⟨hpath, ?_⟩
  intro b
  refine (smoothPathToNearby V b).mono ?_
  intro c hc
  obtain ⟨γ, hγ, h₀, h₁⟩ := hc
  have h := hpath γ hγ
  rw [h₀, h₁] at h
  exact ⟨h, Quot.sound h⟩

end Changes

end

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking
