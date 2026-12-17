import ComplexFiberBundle.Geometry.HodgeVariation.DeRham.SemisimpleSmoothTwist
import ComplexFiberBundle.Geometry.Energy.SemisimpleEnergyPatchChange
import ComplexFiberBundle.Geometry.HodgeVariation.Charts.SemisimplePatchDerivative
import ComplexFiberBundle.Geometry.HodgeVariation.DeRham.SemisimpleFixedPullback

/-! # Closedness of the descended energy form and smoothness of the metric

Closedness is tested after pullback by all smooth parametrizations from
real normed spaces, including ordinary inverse charts. Smoothness of the
metric is tested on arbitrary smooth families of vertical vectors.
-/

noncomputable section

open Filter
open scoped Manifold ContDiff Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

open RelativeSymplectic

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 3500000

universe u v w
attribute [local instance] Submersion.underlyingRealManifold

variable {S : ComplexManifold.{u}} {D : HiggsMorphisms.Object S} {ι : Type w}
  {x : D.total.carrier} {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

local notation "IX" => 𝓘(ℝ,D.total.model)
local notation "TX" => (ModelWithCorners.tangent IX)
local notation "IB" => 𝓘(ℝ,S.model)
local notation "IP" => 𝓘(ℝ,S.model × V)
local notation "J₀" => (Complex.I • ContinuousLinearMap.id ℝ S.model)

namespace BettiPatch

variable (P : BettiPatch D V)

def form : S.model × V → Form (S.model × V) :=
  energyLeviTwoForm P.potential J₀ (fun _ => P.J)

theorem form_apply {m : LocalVariation.{u,v} D x} (c : P.Matches m) (u v : D.total.model) :
    m.nativeEnergyForm u v = P.form (P.point x)
      (mfderiv IX IP P.point x u) (mfderiv IX IP P.point x v) := by
  have hs : baseOrigin D x = c.γ (P.base (D.projection x)) := c.base_germ.self_of_nhds
  have hz : m.betti x = c.ψ (P.marking.betti x) := c.overlap.self_of_nhds
  have he : ContDiffAt ℝ 2 m.energy (c.γ (P.base (D.projection x)),c.ψ (P.marking.betti x)) := by
    rw [← hs,← hz,← m.center]
    exact m.model.energy_smooth
  have hd : DifferentiableAt ℝ m.model.AFamily (c.ψ (P.marking.betti x)) := by
    rw [← hz,← m.center]
    exact m.model.AFamily_differentiable
  erw [m.nativeEnergyForm_apply,P.point_deriv c u,P.point_deriv c v,form,point,
    energyLevi_product_change P.J m.model.AFamily c.base_hol c.smooth he hd c.energy c.hol]
  dsimp only
  erw [c.base_deriv,c.base_deriv,← c.deriv,← c.deriv,← hs,← hz]

end BettiPatch

namespace VariationAtlas

variable (a : VariationAtlas.{u,v,w} D ι) (h : a.SmoothPatches)

theorem patch_smooth (P : BettiPatch D V) (hP : a.CompatibleAt P x) :
    ContMDiffAt IX IP ∞ P.point x ∧ ContDiffAt ℝ ∞ P.potential (P.point x) := by
  obtain ⟨i,hi,⟨c⟩⟩ := hP
  exact ⟨P.point_smooth c,c.potential_smooth⟩

theorem energyForm_patch (P : BettiPatch D V) (hP : a.CompatibleAt P x) (u v : D.total.model) :
    a.energyForm x u v = P.form (P.point x)
      (mfderiv IX IP P.point x u) (mfderiv IX IP P.point x v) := by
  obtain ⟨i,hi,⟨c⟩⟩ := hP
  rw [a.energyForm_eq i hi]
  exact P.form_apply c u v

section Smooth

variable {E H T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace T] [ChartedSpace H T] {p : T} {f : T → D.total.carrier}

include h

theorem energyForm_smooth_along {b c : ∀ t, TangentSpace 𝓘(ℝ,D.total.model) (f t)}
    (hb : ContMDiffAt I TX ∞ (fun t => (⟨f t,b t⟩ : TangentBundle IX D.total.carrier)) p)
    (hc : ContMDiffAt I TX ∞ (fun t => (⟨f t,c t⟩ : TangentBundle IX D.total.carrier)) p) :
    ContMDiffAt I 𝓘(ℝ,ℝ) ∞ (fun t => a.energyForm (f t) (b t) (c t)) p := by
  obtain ⟨i,hi,P,hP⟩ := h (f p)
  have hf := (tangent_smooth_along_iff (M := D.total) (f := f) (w := b)).mp hb |>.1
  have hnear := hP.mono fun _ hy => (a.patch_smooth P hy).1
  have hpot := (a.patch_smooth P hP.self_of_nhds).2
  have h1 := P.point_deriv_smooth (f := f) (w := b) hnear hb
  have h2 := P.point_deriv_smooth (f := f) (w := c) hnear hc
  apply (energyLeviTwoForm_fixed_apply_smooth J₀ P.J (f := P.point ∘ f) hpot
    (hnear.self_of_nhds.comp p hf) h1 h2).congr_of_eventuallyEq
  filter_upwards [hf.continuousAt.eventually hP] with t ht
  exact a.energyForm_patch P ht _ _

theorem metric_smooth {b c : ∀ t, NativeVertical D (f t)}
    (hb : SmoothVerticalAt I f b p) (hc : SmoothVerticalAt I f c p) :
    ContMDiffAt I 𝓘(ℝ,ℝ) ∞ (fun t => (a.descend (f t)).metric (b t) (c t)) p := by
  have hd := a.A_smooth h hc
  apply (a.energyForm_smooth_along h (b := fun t => (b t).val)
    (c := fun t => ((a.descend (f t)).A (c t)).val) hb hd).congr_of_eventuallyEq
  apply Eventually.of_forall
  intro t
  exact ((a.energyForm_vertical (b t) ((a.descend (f t)).A (c t))).trans
    ((a.laws (f t)).tangent.A_orthogonal (b t) (c t))).symm

end Smooth

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

def energyPullback (f : U → D.total.carrier) (t : U) : Form U :=
  let d := mfderiv 𝓘(ℝ,U) IX f t
  (a.energyForm (f t)).bilinearComp d d

include h in
/-- In every smooth parametrization the energy form is smooth and closed. -/
theorem energyPullback_closed {f : U → D.total.carrier} {t : U}
    (hf : ContMDiffAt 𝓘(ℝ,U) IX ∞ f t) :
    ContDiffAt ℝ ∞ (a.energyPullback f) t ∧
      ∀ b c d, exterior (a.energyPullback f) t b c d = 0 := by
  obtain ⟨i,hi,P,hP⟩ := h (f t)
  let g := P.point ∘ f
  obtain ⟨hs,he⟩ := a.patch_smooth P hP.self_of_nhds
  have hg : ContDiffAt ℝ ∞ g t := contMDiffAt_iff_contDiffAt.mp (hs.comp t hf)
  have eq : a.energyPullback f =ᶠ[𝓝 t] fun y =>
      (P.form (g y)).bilinearComp (fderiv ℝ g y) (fderiv ℝ g y) := by
    have hf' := (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp (hf.of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp))
    filter_upwards [hf.continuousAt.eventually hP,hf'] with y hy hd
    have dp := (a.patch_smooth P hy).1.mdifferentiableAt (by simp)
    apply ContinuousLinearMap.ext
    intro b
    apply ContinuousLinearMap.ext
    intro c
    change a.energyForm (f y) (mfderiv 𝓘(ℝ,U) IX f y b) (mfderiv 𝓘(ℝ,U) IX f y c) =
      P.form (P.point (f y)) (fderiv ℝ (P.point ∘ f) y b) (fderiv ℝ (P.point ∘ f) y c)
    have deriv := mfderiv_comp y dp (hd.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at deriv
    refine (a.energyForm_patch P hy (mfderiv 𝓘(ℝ,U) IX f y b)
      (mfderiv 𝓘(ℝ,U) IX f y c)).trans ?_
    exact congrArg₂ (fun v w => P.form (P.point (f y)) v w)
      (DFunLike.congr_fun deriv.symm b) (DFunLike.congr_fun deriv.symm c)
  refine ⟨(pullback_smooth (Ω := P.form) hg (energyLeviTwoForm_fixed_smooth J₀ P.J he)).congr_of_eventuallyEq eq,?_⟩
  intro b c d
  rw [exterior_congr eq]
  exact energyLeviTwoForm_fixed_pullback_closed J₀ P.J hg he b c d

end VariationAtlas

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
