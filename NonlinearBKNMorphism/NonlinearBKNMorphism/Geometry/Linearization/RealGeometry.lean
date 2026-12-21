import NonlinearBKNMorphism.Geometry.Linearization.FrameChange
import NonlinearBKNMorphism.Geometry.Sections.FirstOrder

/-!
# Flat sections of actual smooth bundles

We pass from the Ehresmann splitting and the derivative of the given smooth
section to product coordinates. The two chart identities use the same base
chart but arbitrary nonlinear changes of fiber coordinates.
-/

noncomputable section
open Filter VectorField
open scoped Manifold Topology ContDiff
open NzLean.DifferentialGeometry.Bundle214
open NonlinearBKNMorphism.Sections

namespace NonlinearBKNMorphism.Linearization.RealChart

universe u v w
variable {B V : Type u} {X : Type v} {S : Type w}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
    [TopologicalSpace S] [ChartedSpace B S]
    {f : X → S} (u : SmoothSection B V f) (H : RealConnection B V f)

/-- The fiber coordinate g in a local trivialization with inverse k.
The base chart has forward and inverse maps d and e. -/
structure Coordinates (B V : Type u) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (X : Type v) (S : Type w) where
  d : S → B
  e : B → S
  g : X → V
  k : B × V → X

variable (C : Coordinates B V X S)

/-- Representative of the given smooth section. -/
def localSection (t : B) := C.g (u.map (C.e t))

/-- Vertical components of the actual horizontal lift in the chart. -/
def localLift (p : B × V) : B →L[ℝ] V :=
  (((mfderiv 𝓘(ℝ,B × V) 𝓘(ℝ,V) C.g (C.k p)).toLinearMap.comp (H.lift (C.k p))).comp
    (mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B) C.e p.1).toLinearMap).toContinuousLinearMap

/-- The pointwise data needed when differentiating the graph. -/
structure ChartAt (t : B) : Prop where
  base : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) 2 C.e t
  fiber : ContMDiffAt 𝓘(ℝ,B × V) 𝓘(ℝ,V) 2 C.g (u.map (C.e t))
  decode : C.k (t,localSection u C t) = u.map (C.e t)

variable {u H C} {x : B}

omit [FiniteDimensional ℝ B] [IsManifold 𝓘(ℝ, B × V) ∞ X] in
theorem smooth_localSection (hc : ChartAt u C x) :
    ContDiffAt ℝ 2 (localSection u C) x := by
  have du := (u.smooth (C.e x)).of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)
  exact contMDiffAt_iff_contDiffAt.mp ((hc.fiber.comp (C.e x) du).comp x hc.base)

/-- A flat section in the intrinsic definition satisfies the horizontal
equation in every adapted chart. -/
theorem local_horizontal (h : IsFlat u H) (hc : ChartAt u C x) :
    fderiv ℝ (localSection u C) x = localLift H C (x,localSection u C x) := by
  have dg := hc.fiber.mdifferentiableAt two_ne_zero
  have du := (u.smooth (C.e x)).mdifferentiableAt (by simp)
  have de := hc.base.mdifferentiableAt two_ne_zero
  have dh := mfderiv_comp x (dg.comp (C.e x) du) de
  rw [mfderiv_comp (C.e x) dg du, mfderiv_eq_fderiv] at dh
  apply ContinuousLinearMap.ext
  intro b
  refine (DFunLike.congr_fun dh b).trans ?_
  let r : B := mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B) C.e x b
  change mfderiv 𝓘(ℝ,B × V) 𝓘(ℝ,V) C.g (u.map (C.e x)) (Sections.du u (C.e x) r) =
    mfderiv 𝓘(ℝ,B × V) 𝓘(ℝ,V) C.g (C.k (x,localSection u C x))
      (H.lift (C.k (x,localSection u C x)) r)
  rw [(isFlat_iff u H).mp h, hc.decode]

/-- Proposition `prop:flat_pullback_flat` on the given bundle, in any
adapted chart, evaluated on arbitrary smooth local vector fields.
The section and the connection in this statement are those of §2.1. -/
theorem flat_section_linearization (h : IsFlat u H)
    (hc : ∀ᶠ t in 𝓝 x, ChartAt u C t)
    (hΓ : ContDiffAt ℝ 2 (localLift H C) (x,localSection u C x))
    {v w : B → B} {W : B → V}
    (hv : ContDiffAt ℝ 2 v x) (hw : ContDiffAt ℝ 2 w x) (hW : ContDiffAt ℝ 2 W x) :
    let Γ := localLift H C
    let U := localSection u C
    (∀ (A A' : B × V → V →L[ℝ] V →L[ℝ] V),
      pullback Γ U A v W x = pullback Γ U A' v W x) ∧
    curvature Γ v w (x,U x) = 0 ∧
    (∀ A, pullbackCurvature Γ U A v w W x = -linearize (curvature Γ v w) U x (W x)) ∧
    ((∀ᶠ z in 𝓝 (U x), curvature Γ v w (x,z) = 0) →
      ∀ A, pullbackCurvature Γ U A v w W x = 0) := by
  have h₁ : ∀ᶠ t in 𝓝 x, fderiv ℝ (localSection u C) t = localLift H C (t,localSection u C t) :=
    hc.mono fun _ ht => local_horizontal h ht
  have h₂ := smooth_localSection hc.self_of_nhds
  exact ⟨fun A A' => independent h₁.self_of_nhds A A' v W,
    curvature_on_section h₁ h₂ hΓ hv hw,
    curvature_linearization h₁ h₂ hΓ hv hw hW,
    fun hf => flat_pullback h₁ h₂ hΓ hv hw hW hf⟩


variable {C' : Coordinates B V X S} {K : B × V → V}

/-- A fiber chart change over a common base chart. The input concerns
only coordinates, independently of the section and of H. -/
structure Overlap (f : X → S) (C C' : Coordinates B V X S) (K : B × V → V)
    (p : B × V) : Prop where
  same : C'.e = C.e
  projection : f (C.k p) = C.e p.1
  fiber : C.g (C.k p) = p.2
  inverse : C.d ∘ C.e =ᶠ[𝓝 p.1] id
  second : C'.k (p.1,K p) = C.k p
  base : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B) C.d (C.e p.1)
  param : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B) C.e p.1
  first : MDifferentiableAt 𝓘(ℝ,B × V) 𝓘(ℝ,V) C.g (C.k p)
  transition : C'.g =ᶠ[𝓝 (C.k p)] K ∘ (fun y => (C.d (f y), C.g y))
  diff : DifferentiableAt ℝ K p

/-- The lift law used in `pullback_changeFrame` follows from the manifold
chain rule applied to the original connection and chart transition. -/
theorem related_localLift (H : RealConnection B V f) {p : B × V}
    (h : Overlap f C C' K p) :
    RelatedAt K (localLift H C) (localLift H C') p := by
  let q := C.k p
  have he : C.d (C.e p.1) = p.1 := h.inverse.eq_of_nhds
  have hd := h.base
  rw [← h.projection] at hd
  have df := (H.smoothProjection q).mdifferentiableAt (by simp)
  have db := hd.comp q df
  let l : X → B × V := fun y => (C.d (f y), C.g y)
  have eq : l q = p := Prod.ext (by change C.d (f (C.k p)) = p.1; rw [h.projection, he]) h.fiber
  have dl := db.prodMk_space h.first
  have dK : MDifferentiableAt 𝓘(ℝ,B × V) 𝓘(ℝ,V) K (l q) := by
    rw [eq]
    exact h.diff.mdifferentiableAt
  have ed := h.inverse.mfderiv_eq (I := 𝓘(ℝ,B)) (I' := 𝓘(ℝ,B))
  rw [mfderiv_comp p.1 h.base h.param, mfderiv_id] at ed
  have el : mfderiv 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) l q =
      (mfderiv 𝓘(ℝ,B × V) 𝓘(ℝ,B) (C.d ∘ f) q).prod
        (mfderiv 𝓘(ℝ,B × V) 𝓘(ℝ,V) C.g q) := by
    apply HasMFDerivAt.mfderiv
    exact ⟨dl.continuousAt, db.hasMFDerivAt.2.prodMk h.first.hasMFDerivAt.2⟩
  have ek := h.transition.mfderiv_eq (I := 𝓘(ℝ,B × V)) (I' := 𝓘(ℝ,V))
  change mfderiv 𝓘(ℝ,B × V) 𝓘(ℝ,V) C'.g q = mfderiv 𝓘(ℝ,B × V) 𝓘(ℝ,V) (K ∘ l) q at ek
  rw [mfderiv_comp q dK dl, mfderiv_eq_fderiv, eq, el, mfderiv_comp q hd df] at ek
  intro b
  let a : B := mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B) C.e p.1 b
  change mfderiv 𝓘(ℝ,B × V) 𝓘(ℝ,V) C'.g (C'.k (p.1,K p))
    (H.lift (C'.k (p.1,K p)) (mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B) C'.e p.1 b)) = _
  rw [h.same, h.second, ek]
  have ebase : mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B) C.d (f q)
      (bundleD (B := B) (V := V) f q (H.lift q a)) = b := by
    rw [H.right]
    change mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B) C.d (f (C.k p)) a = b
    rw [h.projection]
    exact DFunLike.congr_fun ed b
  exact congrArg (fun r => fderiv ℝ K p (r,localLift H C p b)) ebase


/-- The two pullback connections computed directly from the same manifold
splitting in any two fiber charts are related on their overlap. The formula
also identifies the new coordinate of the section with K applied to the old
coordinate. -/
theorem pullback_overlap {v : B → B} {W : B → V} (h : IsFlat u H)
    (hc : ChartAt u C x)
    (hov : ∀ᶠ p in 𝓝 (x,localSection u C x), Overlap f C C' K p)
    (hK : ContDiffAt ℝ 2 K (x,localSection u C x))
    (hΓ : DifferentiableAt ℝ (lift (localLift H C) v) (x,localSection u C x))
    (hΔ : DifferentiableAt ℝ (lift (localLift H C') v) (x,localSection u C' x))
    (hW : DifferentiableAt ℝ W x)
    (A A' : B × V → V →L[ℝ] V →L[ℝ] V) :
    localSection u C' x = rechart K (localSection u C) x ∧
    pullback (localLift H C') (localSection u C') A' v
      (changeFrame K (localSection u C) W) x =
      changeFrame K (localSection u C) (pullback (localLift H C) (localSection u C) A v W) x := by
  have ho := hov.self_of_nhds
  have hc' : ∀ᶠ y in 𝓝 x, localSection u C' y = rechart K (localSection u C) y := by
    have ds : ContinuousAt u.map (C.e x) := u.smooth.continuous.continuousAt
    have dm := ds.comp hc.base.continuousAt
    have hx : C'.g =ᶠ[𝓝 (u.map (C.e x))] K ∘ (fun y => (C.d (f y), C.g y)) :=
      hc.decode ▸ ho.transition
    filter_upwards [dm.eventually hx, ho.inverse] with y hy hy'
    change C'.g (u.map (C.e y)) = K (C.d (f (u.map (C.e y))), C.g (u.map (C.e y))) at hy
    change C.d (C.e y) = y at hy'
    rw [u.right, hy'] at hy
    unfold localSection rechart
    rw [ho.same]
    exact hy
  have eq : localSection u C' =ᶠ[𝓝 x] rechart K (localSection u C) := hc'
  have he := eq.eq_of_nhds
  have hΔ' : DifferentiableAt ℝ (lift (localLift H C') v)
      (x,rechart K (localSection u C) x) := he ▸ hΔ
  have hrel := hov.mono fun _ h₀ => related_localLift H h₀
  have hh := local_horizontal h hc
  have du := (smooth_localSection hc).differentiableAt two_ne_zero
  have e := pullback_changeFrame hK du hh hrel hΓ hΔ' hW A A'
  refine ⟨he, ?_⟩
  rw [← e, pullback_eq_horizontal (flat_rechart (hK.differentiableAt two_ne_zero) du hh
    hrel.self_of_nhds)]
  have h₀ : fderiv ℝ (localSection u C') x = localLift H C' (x,localSection u C' x) := by
    rw [eq.fderiv_eq, he]
    exact flat_rechart (hK.differentiableAt two_ne_zero) du hh hrel.self_of_nhds
  rw [pullback_eq_horizontal h₀, horizontal, horizontal, he]

end NonlinearBKNMorphism.Linearization.RealChart
