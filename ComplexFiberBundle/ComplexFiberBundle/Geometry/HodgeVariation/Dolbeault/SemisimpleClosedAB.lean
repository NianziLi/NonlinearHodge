import ComplexFiberBundle.Geometry.HodgeVariation.Dolbeault.SemisimpleFiberForms
import ComplexFiberBundle.Geometry.HodgeVariation.Dolbeault.SemisimpleFiberPullback
import ComplexFiberBundle.Geometry.HodgeVariation.Dolbeault.SemisimpleRotateClosed
import ComplexFiberBundle.Geometry.HodgeVariation.Dolbeault.SemisimpleDolbeaultSlice

/-! # Closedness of the third fundamental form

In a holomorphic Dolbeault fiber chart the second complex structure is
constant. Rotating the restriction of the closed energy form in one slot
therefore gives a closed form. We then descend from this chart to all
smooth parametrizations of a fiber.
-/

noncomputable section

open Filter
open scoped Manifold ContDiff Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

open RelativeSymplectic

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 650000

universe u v w
attribute [local instance] Submersion.underlyingRealManifold

variable {S : ComplexManifold.{u}} {D : HiggsMorphisms.Object S}
  {x : D.total.carrier} {ι : Type w} {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

local notation "IX" => 𝓘(ℝ,D.total.model)
local notation "IB" => 𝓘(ℝ,S.model)
local notation "IU" => 𝓘(ℝ,U)

def ClosedAlong (D : HiggsMorphisms.Object S) (Ω : D.total.carrier → Form D.total.model)
    (f : U → D.total.carrier) (t : U) : Prop :=
  ContDiffAt ℝ ∞ (formAlong (D := D) Ω f) t ∧
    ∀ b c d, exterior (formAlong (D := D) Ω f) t b c d = 0

theorem fiber_deriv_vertical {f : U → D.total.carrier} {t : U}
    (hf : ContMDiffAt IU IX ∞ f t) {s : S.carrier}
    (over : ∀ᶠ y in 𝓝 t, D.projection (f y) = s) (u : U) :
    mfderiv IU IX f t u ∈ NativeVertical D (f t) := by
  have hc : D.projection ∘ f =ᶠ[𝓝 t] fun _ => s := over
  have hd := ChernConnection.mfderiv_real_of_holomorphic (D.projection.holomorphic (f t))
  have e := mfderiv_comp_apply t hd.mdifferentiableAt (hf.mdifferentiableAt (by simp)) u
  rw [hc.mfderiv_eq (I := IU) (I' := IB),mfderiv_const,hd.mfderiv] at e
  exact e.symm

theorem ClosedAlong.rotate {Ω Ω' : D.total.carrier → Form D.total.model}
    {f : U → D.total.carrier} {t : U} (hc : ClosedAlong D Ω f t)
    (J : U →L[ℝ] U) (hJ : ∀ v, J (J v) = -v)
    (skew : ∀ x u v, Ω x u v = -Ω x v u)
    (skew' : ∀ x u v, Ω' x u v = -Ω' x v u)
    (rot : ∀ᶠ y in 𝓝 t, ∀ u v, formAlong (D := D) Ω' f y u v =
      formAlong (D := D) Ω f y (J u) v) : ClosedAlong D Ω' f t := by
  apply rotate_closed J hJ hc.1 hc.2 rot
  filter_upwards [rot] with y hy
  intro u v
  have e : formAlong (D := D) Ω' f y u v = -formAlong (D := D) Ω' f y v u :=
    skew' (f y) _ _
  rw [← hy,e,hy]
  exact (skew (f y) _ _).symm

theorem ClosedAlong.of_factor {Ω : D.total.carrier → Form D.total.model}
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : U → D.total.carrier} {t : U} {σ : W → D.total.carrier} {g : U → W}
    (skew : ∀ x u v, Ω x u v = -Ω x v u)
    (hf : f =ᶠ[𝓝 t] σ ∘ g) (hg : ContDiffAt ℝ ∞ g t)
    (hσ : ContMDiffAt 𝓘(ℝ,W) IX ∞ σ (g t)) (hΩ : ClosedAlong D Ω σ (g t)) :
    ClosedAlong D Ω f t := by
  exact formAlong_closed_of_factor (D := D) (Ω := Ω) (f := f) (σ := σ) (g := g)
    hf hg hσ hΩ (fun u v => skew (σ (g t)) (mfderiv 𝓘(ℝ,W) IX σ (g t) u)
      (mfderiv 𝓘(ℝ,W) IX σ (g t) v))

namespace VariationAtlas

variable (a : VariationAtlas.{u,v,w} D ι) (h : a.SmoothPatches)
include h

theorem formAB_closed_chart (m : LocalVariation.{u,v} D x) :
    ClosedAlong D a.formAB m.fiberB (m.coordB x) := by
  let J : m.W →L[ℝ] m.W := (Complex.I • ContinuousLinearMap.id ℂ m.W).restrictScalars ℝ
  have hJ (v : m.W) : J (J v) = -v := by
    change Complex.I • (Complex.I • v) = -v
    rw [smul_smul,Complex.I_mul_I,neg_one_smul]
  have loc := m.fiberB_local
  have hc : ClosedAlong D a.energyForm m.fiberB (m.coordB x) :=
    a.energyPullback_closed h loc.self_of_nhds.1
  apply hc.rotate J hJ a.energyForm_skew a.formAB_skew
  filter_upwards [loc, eventually_eventually_nhds.mpr loc] with y hy near
  intro u v
  let d := mfderiv 𝓘(ℝ,m.W) IX m.fiberB y
  have vert (b : m.W) : d b ∈ NativeVertical D (m.fiberB y) :=
    fiber_deriv_vertical hy.1 (s := D.projection x) (near.mono fun _ l => l.2.1) b
  change a.formAB (m.fiberB y) (d u) (d v) = a.energyForm (m.fiberB y) (d (J u)) (d v)
  have hj : d (J u) = Complex.I • (show D.total.model from d u) := hy.2.2 u
  rw [hj]
  exact a.rotate_B ⟨_,vert u⟩ ⟨_,vert v⟩

/-- Closedness does not depend on the chosen fiber coordinate or require
the parametrization to be immersive. -/
theorem formAB_closed {f : U → D.total.carrier} {t : U}
    (hf : ContMDiffAt IU IX ∞ f t) (over : ∀ᶠ y in 𝓝 t, D.projection (f y) = D.projection (f t)) :
    ClosedAlong D a.formAB f t := by
  obtain ⟨i,hi⟩ := a.covers (f t)
  let m := a.chart i (f t) hi
  have fac : f =ᶠ[𝓝 t] m.fiberB ∘ (m.coordB ∘ f) := by
    filter_upwards [over,hf.continuousAt.eventually m.fiberB_back] with y hy hback
    exact (hback hy).symm
  have hg := contMDiffAt_iff_contDiffAt.mp (m.coordB_smooth.comp t hf)
  exact ClosedAlong.of_factor (D := D) (Ω := a.formAB) (f := f) (t := t)
    (σ := m.fiberB) (g := m.coordB ∘ f) a.formAB_skew fac hg
    m.fiberB_local.self_of_nhds.1 (a.formAB_closed_chart h m)

end VariationAtlas

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
