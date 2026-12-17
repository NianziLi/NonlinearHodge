import ComplexFiberBundle.Geometry.HodgeVariation.DeRham.SemisimpleDeRhamDbar
import ComplexFiberBundle.Geometry.HodgeVariation.DeRham.SemisimpleDeRhamTwist

/-! # Intrinsic characterization of the symplectic lift on the flat side

The symplectic term in the connection formula can also be computed
without the Higgs field, by taking orthogonal lifts for the transported
closed energy form. Its vertical restriction is the Kähler form of the
transported metric for the complex structure of the given flat fiber.
-/

noncomputable section

open Filter
open scoped Manifold ContDiff Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

open FlatCharts

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

universe u v w
attribute [local instance] Submersion.underlyingRealManifold

variable {S X Y : ComplexManifold.{u}} {D : HiggsMorphisms.Object S}
  {ι : Type w} {κ : Type u} {a : VariationAtlas.{u,v,w} D ι}
  {π : X.carrier → S.carrier}
  {τ : ∀ z, TangentSequence.HorizontalLift (E := X.model) (B := S.model) π z}
  {A : HorizontalProducts X S Y π τ κ}

namespace DeRhamComparison

variable (G : DeRhamComparison a A) (h : a.SmoothPatches)

local notation "JA" => 𝓘(ℂ,ComplexManifold.model (a.bettiSpace h))
local notation "JX" => 𝓘(ℂ,X.model)
local notation "ID" => 𝓘(ℝ,D.total.model)
local notation "IX" => 𝓘(ℝ,X.model)

local notation "JS" => 𝓘(ℂ,S.model)
local notation "Vπ" z => TangentSequence.Vertical (E := X.model) (B := S.model) π z
local notation "dπ" z => TangentSequence.projection (E := X.model) (B := S.model) π z

open RelativeSymplectic

def omega (z : X.carrier) : Form X.model :=
  let d := mfderiv IX ID (G.smoothComparison h).symm z
  (a.energyForm ((G.smoothComparison h).symm z)).bilinearComp d d

theorem omega_apply (x : D.total.carrier) (v w : X.model) :
    G.omega h (G.comparison x) v w =
      a.energyForm x ((G.tangentEquiv h x).symm v) ((G.tangentEquiv h x).symm w) := by
  rw [G.tangentEquiv_symm_apply,G.tangentEquiv_symm_apply]
  change a.energyForm ((G.smoothComparison h).symm (G.smoothComparison h x)) _ _ = _
  rw [Diffeomorph.symm_apply_apply]
  rfl

theorem omega_transport (x : D.total.carrier) (v w : D.total.model) :
    G.omega h (G.comparison x) (G.differential h x v) (G.differential h x w) =
      a.energyForm x v w := by
  rw [G.omega_apply]
  change a.energyForm x ((G.tangentEquiv h x).symm (G.tangentEquiv h x v))
    ((G.tangentEquiv h x).symm (G.tangentEquiv h x w)) = _
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

theorem omega_vertical (x : D.total.carrier) (v w : Vπ (G.comparison x)) :
    G.omega h (G.comparison x) v.val w.val =
      (a.descend x).metric (G.beta h x (Complex.I • v)) (G.beta h x w) := by
  obtain ⟨b,rfl⟩ := (G.verticalEquiv h x).surjective v
  obtain ⟨c,rfl⟩ := (G.verticalEquiv h x).surjective w
  erw [G.beta_isometric,← G.verticalEquiv_complex,LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply,G.verticalEquiv_apply,G.verticalEquiv_apply,
    G.omega_transport,a.energyForm_vertical]

/-- The energy-orthogonal lifting condition characterizes each vector,
even without assuming the potential lift is complex linear. -/
theorem symplectic_iff (x : D.total.carrier) (μ : S.model) (v : X.model) :
    v = (G.symplecticLift h x).val μ ↔
    (dπ (G.comparison x)) v = μ ∧
      ∀ w : Vπ (G.comparison x), G.omega h (G.comparison x) v w.val = 0 := by
  have orth (w : Vπ (G.comparison x)) :
      G.omega h (G.comparison x) ((G.symplecticLift h x).val μ) w.val = 0 := by
    obtain ⟨b,rfl⟩ := (G.verticalEquiv h x).surjective w
    erw [G.symplecticLift_apply,G.verticalEquiv_apply,G.omega_transport]
    exact (a.symplectic_orthogonal_iff (a.descend x).symplectic).mp rfl μ b.val b.property
  constructor
  · intro he
    rw [he]
    exact ⟨(G.symplecticLift h x).property μ,orth⟩
  · rintro ⟨hp,ho⟩
    obtain ⟨u,hu⟩ := (G.differential_bijective h x).surjective v
    have p : VariationAtlas.proj (D := D) x u = μ :=
      (G.differential_projects h x u).symm.trans ((congrArg (dπ (G.comparison x)) hu).trans hp)
    have hd : u - (show D.total.model from (a.descend x).symplectic.val μ) = 0 := by
      apply a.energyForm_nondegenerate x
      · change VariationAtlas.proj (D := D) x (u - (show D.total.model from (a.descend x).symplectic.val μ)) = 0
        rw [map_sub,p]
        exact sub_eq_zero.mpr ((a.descend x).symplectic.property μ).symm
      · intro b hb
        have h₁ := ho (G.verticalEquiv h x ⟨b,hb⟩)
        have h₂ := orth (G.verticalEquiv h x ⟨b,hb⟩)
        rw [← hu,G.verticalEquiv_apply,G.omega_transport] at h₁
        erw [G.symplecticLift_apply,G.verticalEquiv_apply,G.omega_transport] at h₂
        rw [map_sub,ContinuousLinearMap.sub_apply,h₁,h₂,sub_zero]
    rw [← hu,sub_eq_zero.mp hd,G.symplecticLift_apply]

variable {U : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]

def omegaAlong (f : U → X.carrier) (t : U) : Form U :=
  let d := mfderiv 𝓘(ℝ,U) IX f t
  (G.omega h (f t)).bilinearComp d d

theorem omega_closed {f : U → X.carrier} {t : U} (hf : ContMDiffAt 𝓘(ℝ,U) IX ∞ f t) :
    ContDiffAt ℝ ∞ (G.omegaAlong h f) t ∧
      ∀ b c d, exterior (G.omegaAlong h f) t b c d = 0 := by
  let g := (G.smoothComparison h).symm
  have cl := (theorem_6_32_semisimple_of_atlas a h).energy_closed (g.contMDiffAt.comp t hf)
  have he : G.omegaAlong h f =ᶠ[𝓝 t] formAlong (D := D) a.energyForm (g ∘ f) := by
    have near := (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp
      (hf.of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp))
    filter_upwards [near] with y hy
    unfold formAlong
    rw [mfderiv_comp y (g.contMDiffAt.mdifferentiableAt (by simp)) (hy.mdifferentiableAt one_ne_zero)]
    rfl
  exact ⟨cl.1.congr_of_eventuallyEq he,fun b c d => (exterior_congr he b c d).trans (cl.2 b c d)⟩

end DeRhamComparison

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
