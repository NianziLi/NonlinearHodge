import NonlinearBKNMorphism.Geometry.Correspondence.ProductBox

/-!
# Minimal coupling from the curvature Hamiltonian on a bundle

The potential is a smooth section of the pullback of the bundle of
two-forms on the base. Its Hamiltonian identity is tested on vertical
tangent vectors using the curvature bracket of horizontal lifts on X.
Product boxes and their coordinate fields are obtained from the bundle.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Global

open Filter Set Sections Subfibrations VectorField
open scoped Manifold ContDiff Topology

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace (B × V) X]
  [TopologicalSpace S] [ChartedSpace B S]

variable {f : X → S} {M : X → Coupling.TwoForm B}

/-- Coefficients of a two-form along f in a base chart. -/
def coefficients (f : X → S) (M : X → Coupling.TwoForm B) (r : S) (x : X) :
    Coupling.TwoForm B :=
  (M x).compContinuousLinearMap (D B B (chartAt B r).symm (chartAt B r (f x)))

/-- Regularity as a section of the pullback bundle, using the given
atlas of the base. -/
def SmoothAlong (f : X → S) (M : X → Coupling.TwoForm B) : Prop :=
  ∀ r x, f x ∈ (chartAt B r).source →
    ContMDiffAt 𝓘(ℝ,B × V) 𝓘(ℝ,Coupling.TwoForm B) ∞ (coefficients f M r) x

variable [IsManifold 𝓘(ℝ,B) ∞ S]

/-- Evaluating a smooth section along the differential of f gives a
smooth form on X. -/
theorem SmoothAlong.total_smooth (hm : SmoothAlong (V := V) f M)
    (hf : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,B) ∞ f) :
    SmoothTwo (total (B × V) f M) := by
  intro n p U ho hp t ht
  let r := f (p t)
  let k := chartAt B r
  have hk : r ∈ k.source := mem_chart_source _ _
  have cf : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ k k.source := contMDiffOn_chart
  have ci : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ k.symm k.target := contMDiffOn_chart_symm
  have hg := hp.contMDiffAt (ho.mem_nhds ht)
  let g := k ∘ f ∘ p
  have h : ContDiffAt ℝ ∞ g t := contMDiffAt_iff_contDiffAt.mp
    ((cf.contMDiffAt (k.open_source.mem_nhds hk)).comp t ((hf _).comp t hg))
  have hd := (contMDiffAt_iff_contDiffAt.mpr (h.fderiv_right (m := ∞) (by simp)))
    |>.compContinuousLinearMapCLM (ι := Fin 2) (F₃ := ℝ)
  have hc := (hm r (p t) hk).comp t hg
  apply ContDiffAt.contDiffWithinAt
  apply (contMDiffAt_iff_contDiffAt.mp (hd.clm_apply hc)).congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds ht, ((hf _).continuousAt.comp hg.continuousAt).preimage_mem_nhds
    (k.open_source.mem_nhds hk)] with z hz hs
  change f (p z) ∈ k.source at hs
  have ha := (cf.contMDiffAt (k.open_source.mem_nhds hs)).mdifferentiableAt (by simp)
  have hb := (ci.contMDiffAt (k.open_target.mem_nhds (k.map_source hs))).mdifferentiableAt
    (by simp)
  let R := Fin n → ℝ
  have act (a : R) :
      D B B k.symm (k (f (p z))) (fderiv ℝ g z a) =
        D (B × V) B f (p z) (D R (B × V) p z a) := by
    have e : k.symm ∘ g =ᶠ[𝓝 z] f ∘ p :=
      (((hf _).continuousAt.comp (hp.contMDiffAt (ho.mem_nhds hz)).continuousAt).eventually
        (k.open_source.eventually_mem hs)).mono fun _ hy => k.left_inv hy
    have eq := e.mfderiv_eq (I := 𝓘(ℝ,R)) (I' := 𝓘(ℝ,B))
    have h₁ := (hp.contMDiffAt (ho.mem_nhds hz)).mdifferentiableAt (by simp)
    have h₂ := (hf (p z)).mdifferentiableAt (by simp)
    have h₃ : MDifferentiableAt 𝓘(ℝ,R) 𝓘(ℝ,B) g z := ha.comp z (h₂.comp z h₁)
    rw [mfderiv_comp z hb h₃, mfderiv_eq_fderiv, mfderiv_comp z h₂ h₁] at eq
    exact DFunLike.congr_fun eq a
  change plot (total (B × V) f M) p z =
    ((M (p z)).compContinuousLinearMap (D B B k.symm (k (f (p z))))).compContinuousLinearMap
      (fderiv ℝ g z)
  apply two_ext
  intro a b
  rw [plot_eval,eval_comp,eval_comp,act,act]
  exact eval_comp (M (p z)) (D (B × V) B f (p z)) (D R (B × V) p z a)
    (D R (B × V) p z b)

variable [IsManifold 𝓘(ℝ,B × V) ∞ X]
    {Ω : Subfibrations.TwoForm (B × V) X} {H : RealConnection B V f}

/-- In each base chart, the comoment of the curvature has vertical
differential equal to minus contraction by that curvature. The bracket
is the manifold Lie bracket of the horizontal lifts on X. -/
def CurvatureHamiltonian (H : RealConnection B V f)
    (Ω : Subfibrations.TwoForm (B × V) X) (M : X → Coupling.TwoForm B) : Prop :=
  ∀ r x, f x ∈ (chartAt B r).source → ∀ a b : B, ∀ v : B × V, D (B × V) B f x v = 0 →
    D (B × V) ℝ (fun y => coefficients f M r y ![a,b]) x v =
      -val Ω x ![mlieBracket 𝓘(ℝ,B × V) (horizontalAxis H r a) (horizontalAxis H r b) x,v]

namespace Coordinates

variable {s : S} (d : Coordinates B V f s) {t : B × V} (ht : t ∈ d.c.O ×ˢ d.c.Df)
    (hm : SmoothAlong (V := V) f M)

omit [IsManifold 𝓘(ℝ,B) ∞ S] [IsManifold 𝓘(ℝ,B × V) ∞ X] in
include ht hm in
private theorem scalar_diff (a b : B) :
    MDifferentiableAt 𝓘(ℝ,B × V) 𝓘(ℝ,ℝ) (fun y => coefficients f M d.center y ![a,b])
      (d.c.p t) :=
  (ContinuousAlternatingMap.apply ℝ B ℝ ![a,b]).differentiableAt.mdifferentiableAt.comp
    (d.c.p t) ((hm _ _ (d.base_mem ht)).mdifferentiableAt (by simp))

omit [IsManifold 𝓘(ℝ,B) ∞ S] [IsManifold 𝓘(ℝ,B × V) ∞ X] in
include ht in
private theorem potential_eq (a b : B) :
    potential d.c M a b =ᶠ[𝓝 t] (fun y => coefficients f M d.center y ![a,b]) ∘ d.c.p := by
  filter_upwards [(d.c.openO.prod d.c.openDf).mem_nhds ht] with z hz
  rw [Function.comp_apply, coefficients, eval_comp]
  change potential d.c M a b z =
    M (d.c.p z) ![baseAxis d.center a (f (d.c.p z)),baseAxis d.center b (f (d.c.p z))]
  rw [d.base_axis hz, d.base_axis hz]; rfl

variable [FiniteDimensional ℝ B] [FiniteDimensional ℝ V]

/-- Realization of the Hamiltonian identity in any smooth product box.
Both the horizontal field and the derivative of the potential are
computed from the original manifold data. -/
def hamiltonian (hm : SmoothAlong (V := V) f M) (ham : CurvatureHamiltonian H Ω M) :
    Hamiltonian d.c Ω (fun x => LinearMap.toContinuousLinearMap (H.lift x)) M where
  H := d.fields H
  diff a z hz := ((d.fields_smooth hz H a).differentiableAt (by simp)).differentiableWithinAt
  proj a _ hz := d.fields_proj hz H a
  lift a _ hz := d.fields_lift hz H a
  regular a b z hz := by
    have h := (d.scalar_diff hz hm a b).comp z ((d.p_smooth hz).mdifferentiableAt (by simp))
    exact ((mdifferentiableAt_iff_differentiableAt.mp h).congr_of_eventuallyEq
      (d.potential_eq hz a b)).differentiableWithinAt
  ham a b z hz v hv := by
    have eq := (d.potential_eq (M := M) hz a b).mfderiv_eq
      (I := 𝓘(ℝ,B × V)) (I' := 𝓘(ℝ,ℝ))
    rw [mfderiv_eq_fderiv, mfderiv_comp z (d.scalar_diff hz hm a b)
      ((d.p_smooth hz).mdifferentiableAt (by simp))] at eq
    have h : D (B × V) B f (d.c.p z) (D (B × V) (B × V) d.c.p z v) = 0 := by
      rw [d.c.projection_derivative H.smoothProjection z hz, hv, map_zero]
    rw [plot_eval,d.bracket hz H]
    exact (DFunLike.congr_fun eq v).trans (ham _ _ (d.base_mem hz) a b _ h)

end Coordinates

section ComplexBundle

open NzLean.ComplexGeometry.Definition21 NzLean.DifferentialGeometry.Bundle214

variable {E F : Type u} {Z : Type v} {N : Type w} {Y : Type z}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
  [ChartedSpace (E × F) Z] [IsManifold 𝓘(ℝ, E × F) ∞ Z]
  [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
  [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) 1 N]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace F Y] [IsManifold 𝓘(ℝ, F) ∞ Y]
  (P : ComplexFiberBundleOver E F Z N Y)

  [IsManifold 𝓘(ℝ,E) ∞ N]


variable {P} {K : RealConnection E F P.f} {W : Subfibrations.TwoForm (E × F) Z}
  {U : Z → Coupling.TwoForm E} [FiniteDimensional ℝ E]

/-- The local Hamiltonian cover is supplied by the bundle, the smooth
connection and the Hamiltonian identity for curvature. -/
theorem bundle_hamiltonian_cover (hm : SmoothAlong (V := F) P.f U)
    (ham : CurvatureHamiltonian K W U) :
    HamiltonianCover F P.f W (fun x => LinearMap.toContinuousLinearMap (K.lift x)) U := by
  intro s x
  obtain ⟨d,h⟩ := bundle_coordinates P s x
  exact ⟨d.c,⟨d.hamiltonian hm ham⟩,h⟩

variable [ConnectedSpace Y]
    (hs : SmoothTwo W) (hc : ClosedTwo W)
    (orth : ∀ x a v, D (E × F) E P.f x v = 0 → val W x ![K.lift x a,v] = 0)
    (hm : SmoothAlong (V := F) P.f U) (ham : CurvatureHamiltonian K W U)

include hs hc orth hm ham in
/-- Corollary 4.6. Descent of the corrected horizontal form on an
actual complex fiber bundle with connected fibers. -/
theorem bundle_minimal :
    ∃! ζ : Subfibrations.TwoForm E N, SmoothTwo ζ ∧ ∀ x a b,
      val W x ![K.lift x a,K.lift x b] + U x ![a,b] = val ζ (P.f x) ![a,b] :=
  minimal_coupling (bundle_submersion P) hs hc orth (smooth_block K hs)
    (hm.total_smooth P.smooth) (bundle_hamiltonian_cover hm ham)

end ComplexBundle

end NonlinearBKNMorphism.Coupling.Global
