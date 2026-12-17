import ComplexFiberBundle.Geometry.HodgeVariation.CTWNegativeReadout
import ComplexFiberBundle.Geometry.HodgeVariation.ModelSliceRegularity
noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal

open ComplexFiberBundle.Geometry.HodgeVariation
open OrbitDefect OrbitDefect.BundleTypes OrbitDefect.Marked
open Isom
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6


open SurfaceMarking MarkedAtlas RadialMark DiskParametrix.Projective
open SmoothModel OrbitDefect.JointReal

universe u v w

variable {X : Type u} {S : Type v} {G : Type} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)} {f : X → S}
    [T2Space G] [ConnectedSpace G]
    {A : SmoothProjectiveCurves f}
    {genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g}
    {L : ComplexLieChart e} {s : S}

namespace RadialCoordinates.Compatible

variable {R : RadialCoordinates A genus L s}
    {κ : Type w} {c : R.Base → κ → OpenPartialHomeomorph (CurveFiber f s) ℂ}
    (hc : R.Compatible c) (ss : SemisimpleGroup G)
    {Y : bundleLabels A genus L s ss → Type*}
    (χ : ∀ δ : bundleLabels A genus L s ss, ∀ b,
      Marked.GoodFiber (ℂ × Coord d) (rep δ).A (c b) (hodgeGroup L) 1 ≃ Y δ)
    (Hₛ : R.actualCenter ss ≃ FiberSpace L (curveCoordinates A) s)

variable {C : GeometricChart (R.actualPlots ss)} {x : C.D.Pts}
    {D : QuotientChart L (curveCoordinates A)} {d₀ : D.D.Pts} {r : S}

/-- Reading the scaled marked class in a fiber chart on the center
surface. The germ is smooth on the entire smooth slice near zero and
its restriction to the given family reads the negative comparison. -/
theorem read_slice
    (k : ProductGerm (hc.negMap ss χ Hₛ) (flatProduct R.N L).product C x D d₀ r)
    (g : ProductGerm.FiberCoordinates D s d₀)
    (hp : let _ := R.top
          ProductReadout (R.bundleAtlas ss) c (hodgeGroup L) 1 (hc.jointRead ss χ Hₛ) R.T ∞)
    (δ : bundleLabels A genus L s ss) :
    let _ := R.top
    let hg := (LieCharts.ofComplex e L).complexSemisimple ss
    let α := fun y => (R.α y).symm
    let P := toModel (SmoothModel.rep δ).pr
    let f₀ := Representatives.forget hg c P
    let e₀ := Representatives.branchEquiv hg c R.φ α P
    ∀ (O : FiniteSlices (Representatives.ambient hg c P)),
      Representatives.CenterCharts hg c P O R.T →
      ∀ (i : O.I) (F : Coord C.D.dim → Coord (O.d i)),
      F x.val = 0 → ContinuousAt F x.val →
      (∀ᶠ u in 𝓝 x, ∃ v, hc.toMarked ss (C.c u) = Sigma.mk δ v ∧
        F u.val ∈ O.U i ∧ O.label i (F u.val) = f₀ (e₀ v).val.1) →
      ∃ χ₀ : Coord (O.d i) → Coord g.n, χ₀ 0 = 0 ∧ ContDiffAt ℝ ∞ χ₀ 0 ∧
        (∀ᶠ z in 𝓝 0, ∀ y, O.label i z = f₀ y →
          g.value (χ₀ z) = flatValue (hc.readSigned ss χ Hₛ ⟨δ,y⟩)) ∧
        ∀ᶠ u in 𝓝 x, ∀ hu : (hc.negMap ss χ Hₛ (C.c u)).val.val.1 ∈ R.N.domain,
          g.value (χ₀ (F u.val)) = markedClass R.N (hc.negMap ss χ Hₛ (C.c u)).val hu := by
  let _ := R.top
  intro _ hg α P f₀ e₀ O h i F hf hd he
  have hv (u : C.D.Pts) (v) (heq : hc.toMarked ss (C.c u) = Sigma.mk δ v) :
      ((flatProduct R.N L).τ (hc.negMap ss χ Hₛ (C.c u))).2 =
        hc.readSigned ss χ Hₛ ⟨δ,(e₀ v).val.1⟩ := by
    rw [hc.signed_marking ss χ Hₛ,heq]
    rfl
  obtain ⟨v,hv₀,_,hx⟩ := he.self_of_nhds
  rw [hf] at hx
  have hc₀ : chartPoint D d₀ = (hc.readSigned ss χ Hₛ ⟨δ,(e₀ v).val.1⟩).val :=
    k.center.symm.trans (congrArg Subtype.val (hv x v hv₀))
  have hs := O.center_saturated h.overlap h.centered
    (Marked.families_stable (ℂ × Coord d) (X := fun _ => CurveFiber f s)
      (V := fun _ => (Representatives.onModel hg P).Total)
      (fun _ => (Representatives.onModel hg P).A) c (hodgeGroup L) 1 R.T) h.localFamilies i
  obtain ⟨χ₀,h₀,ds,hs⟩ := slice_character g (R.bundleAtlas ss) c (hodgeGroup L) 1
    (hc.jointRead ss χ Hₛ) R.T hp δ O i (Representatives.marked_charts hg c P O h).op
    hs (Representatives.forget_injective hg c P) (e₀ v).val.1 hx
    (neg_ne_zero.mpr factor_nonzero) hc₀
  refine ⟨χ₀,h₀,ds,hs,?_⟩
  have t : Tendsto (fun u : C.D.Pts => F u.val) (𝓝 x) (𝓝 0) := by
    rw [← hf]
    exact hd.tendsto.comp (continuous_subtype_val.tendsto x)
  filter_upwards [he,t.eventually hs] with u hu hr
  obtain ⟨w,hw,_,e'⟩ := hu
  intro hu
  rw [markedClass_eq]
  exact (hr _ e').trans (congrArg (flatValue (L := L) (A := A)) (hv u w hw).symm)

end RadialCoordinates.Compatible
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
