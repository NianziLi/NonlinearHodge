import ComplexFiberBundle.Geometry.HodgeVariation.Betti.SemisimpleBettiReconstruction

/-! # Comparison with independent de Rham fiber coordinates

A chart on the flat fiber is allowed to be nonlinear. We require a real
differential at the marked point which identifies the two fiber complex
structures. Holomorphicity and the kernel of the resulting function on the
reconstructed total space are consequences, not additional input.
-/

noncomputable section

open Filter
open scoped Manifold ContDiff Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2400000

universe u v w
attribute [local instance] Submersion.underlyingRealManifold

variable {S Y : ComplexManifold.{u}} {D : HiggsMorphisms.Object S} {x : D.total.carrier}

local notation "IX" => 𝓘(ℝ,D.total.model)
local notation "IY" => 𝓘(ℝ,Y.model)
local notation "JY" => 𝓘(ℂ,Y.model)

namespace LocalVariation

variable (m : LocalVariation.{u,v} D x)

theorem db_surjective : Function.Surjective m.db := by
  intro v
  exact ⟨(m.frame.symm v).val, (m.db_vertical _).trans (m.frame.apply_symm_apply v)⟩

theorem db_verticalPart (v : D.total.model) :
    m.db (m.data.verticalPart v).val = m.db v := by
  change m.db (v - (show D.total.model from m.flat.val (VariationAtlas.proj (D := D) x v))) = _
  rw [map_sub,m.db_stationary,sub_zero]

theorem db_totalA (v : D.total.model) :
    m.db (m.data.totalA v) = m.model.A (m.db v) := by
  erw [m.data.totalA_apply,map_add]
  have hs (μ : S.model) : m.db (m.data.gm.val μ) = 0 := m.db_stationary μ
  erw [hs,zero_add,m.db_vertical]
  exact (m.frame_complexA _).trans
    (congrArg m.model.A ((m.db_vertical _).symm.trans (m.db_verticalPart v)))

theorem db_zero_iff (v : D.total.model) :
    m.db v = 0 ↔ ∃ μ : S.model, m.flat.val μ = v := by
  constructor
  · intro hv
    have hz : m.frame (m.data.verticalPart v) = 0 :=
      (m.db_vertical _).symm.trans ((m.db_verticalPart v).trans hv)
    have he := m.frame.injective (hz.trans (map_zero m.frame).symm)
    exact ⟨VariationAtlas.proj (D := D) x v,(sub_eq_zero.mp (congrArg Subtype.val he)).symm⟩
  · rintro ⟨μ,rfl⟩
    exact m.db_stationary μ

/-- The Betti-to-flat-fiber coordinate germ in a marking. Only its first
derivative at the center is used. -/
structure FiberCoordinate (Y : ComplexManifold.{u}) where
  φ : m.V → Y.carrier
  regular : MDifferentiableAt 𝓘(ℝ,m.V) 𝓘(ℝ,Y.model) φ (m.betti x)
  bijective : Function.Bijective (mfderiv 𝓘(ℝ,m.V) 𝓘(ℝ,Y.model) φ (m.betti x))
  complex : ∀ v : m.V, mfderiv 𝓘(ℝ,m.V) 𝓘(ℝ,Y.model) φ (m.betti x) (m.model.A v) =
    Complex.I • (show Y.model from mfderiv 𝓘(ℝ,m.V) 𝓘(ℝ,Y.model) φ (m.betti x) v)

namespace FiberCoordinate

variable {m} (c : m.FiberCoordinate Y)

def readout : D.total.carrier → Y.carrier := c.φ ∘ m.betti

def derivative : m.V →L[ℝ] Y.model := mfderiv 𝓘(ℝ,m.V) IY c.φ (m.betti x)

theorem readout_deriv (v : D.total.model) :
    mfderiv IX IY c.readout x v = c.derivative (m.db v) :=
  mfderiv_comp_apply x c.regular m.regular v

theorem readout_complex (v : D.total.model) :
    mfderiv IX IY c.readout x (m.data.totalA v) =
      Complex.I • (show Y.model from mfderiv IX IY c.readout x v) := by
  rw [c.readout_deriv,c.readout_deriv,m.db_totalA]
  exact c.complex _

end FiberCoordinate

end LocalVariation

namespace VariationAtlas

variable {ι : Type w} (a : VariationAtlas.{u,v,w} D ι) (h : a.SmoothPatches)
  (i : ι) (hx : x ∈ a.domain i) (c : (a.chart i x hx).FiberCoordinate Y)

local notation "JA" => 𝓘(ℂ,ComplexManifold.model (a.bettiSpace h))

def fiberReadout : (a.bettiSpace h).carrier → Y.carrier := c.readout

theorem fiberReadout_holomorphic :
    MDifferentiableAt JA JY (a.fiberReadout h i hx c) (show (a.bettiSpace h).carrier from x) := by
  apply (a.bettiAtlas h).holomorphicAt_from Y c.readout x
    (c.regular.comp x (a.chart i x hx).regular)
  intro v
  unfold bettiJ
  rw [a.descend_eq i hx]
  exact c.readout_complex v

theorem fiberReadout_deriv (v : D.total.model) :
    mfderiv JA JY (a.fiberReadout h i hx c) (show (a.bettiSpace h).carrier from x)
      ((a.bettiAtlas h).change x v) = c.derivative ((a.chart i x hx).db v) :=
  ((a.bettiAtlas h).change_apply Y (f := a.fiberReadout h i hx c) (x := x)
    (a.fiberReadout_holomorphic h i hx c) v).trans (c.readout_deriv v)

theorem fiberReadout_surjective :
    Function.Surjective (mfderiv JA JY (a.fiberReadout h i hx c)
      (show (a.bettiSpace h).carrier from x)) := by
  intro z
  obtain ⟨u,hu⟩ := c.bijective.2 z
  obtain ⟨v,hv⟩ := (a.chart i x hx).db_surjective u
  refine ⟨(a.bettiAtlas h).change x v,?_⟩
  rw [a.fiberReadout_deriv h i hx c,hv]
  exact hu

theorem fiberReadout_kernel :
    LinearMap.ker (mfderiv JA JY (a.fiberReadout h i hx c)
      (show (a.bettiSpace h).carrier from x)).toLinearMap = LinearMap.range (a.bettiLift h x).val := by
  ext w
  obtain ⟨v,rfl⟩ := ((a.bettiAtlas h).change_bijective x).surjective w
  erw [LinearMap.mem_ker,ContinuousLinearMap.coe_coe,a.fiberReadout_deriv h i hx c,LinearMap.mem_range]
  have eq : c.derivative ((a.chart i x hx).db v) = 0 ↔
      ∃ μ : S.model, (a.descend x).gm.val μ = v := by
    rw [a.descend_eq i hx]
    have inj : Function.Injective c.derivative := c.bijective.1
    exact (show c.derivative ((a.chart i x hx).db v) = 0 ↔ (a.chart i x hx).db v = 0 from
      ⟨fun e => inj (e.trans (map_zero c.derivative).symm),fun e => by rw [e,map_zero]⟩).trans
      ((a.chart i x hx).db_zero_iff v)
  erw [eq]
  apply exists_congr
  intro μ
  erw [← a.transport_gm h x μ]
  exact ((a.bettiAtlas h).change_bijective x).injective.eq_iff.symm

end VariationAtlas

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
