import ComplexFiberBundle.Geometry.HodgeVariation.Charts.SemisimpleNativeReconstruction
import ComplexFiberBundle.Geometry.Energy.SemisimpleNativeEnergy
import ComplexFiberBundle.Geometry.Energy.TangentSymplecticConnection

/-! # The descended energy form and the intrinsic orthogonal lift

We identify the full energy form on the total-space tangent. On vertical
vectors its value is the Kähler form for the Betti complex structure.
Its orthogonal lift is exactly the splitting reconstructed from the Higgs field.
-/

noncomputable section

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

open RelativeSymplectic

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 3200000

universe u v w
variable {S : ComplexManifold.{u}} {D : HiggsMorphisms.Object S}
  {x : D.total.carrier}

local notation "p" => TangentSequence.projection (E := D.total.model) (B := S.model) D.projection x
local notation "πR" => realProjection (E := D.total.model) (B := S.model) D.projection x

namespace LocalVariation

variable (m : LocalVariation.{u,v} D x)

theorem energy_coordinates (u v : D.total.model) :
    m.nativeEnergyForm u v =
      productLeviForm m.energy baseJ m.model.AFamily
        (baseOrigin D x,m.transition (baseOrigin D x) (m.q (baseOrigin D x) m.y))
        (p u,m.db u) (p v,m.db v) := by
  rw [m.nativeEnergyForm_apply,← m.center]
  exact energyLeviTwoForm_apply m.energy (Complex.I • ContinuousLinearMap.id ℝ S.model)
    m.model.AFamily _ _ _ _ m.model.energy_smooth m.model.AFamily_differentiable

theorem energy_vertical (u v : NativeVertical D x) :
    m.nativeEnergyForm u.val v.val = m.metric (m.complexA u) v := by
  have hu : p u.val = 0 := u.property
  have hv : p v.val = 0 := v.property
  erw [m.energy_coordinates,hu,hv,m.db_vertical,m.db_vertical,
    m.model.fiber_potential,metric,m.frame_complexA]

theorem energy_lift_iff (L : NativeLift D x) (μ : S.model) :
    (∀ v : NativeVertical D x, m.nativeEnergyForm (L.val μ) v.val = 0) ↔
    m.model.IsSymplecticCorrection μ (m.frame (Splittings.difference L m.flat μ)) := by
  have offset : -(m.frame (Splittings.difference L m.flat μ)) = m.db (L.val μ) := by
    erw [← m.db_vertical]
    change -m.db (m.flat.val μ - L.val μ) = _
    erw [map_sub,m.db_stationary,zero_sub,neg_neg]
  have coord (v : NativeVertical D x) :
      m.nativeEnergyForm (L.val μ) v.val =
        productLeviForm m.energy baseJ m.model.AFamily
          (baseOrigin D x,m.transition (baseOrigin D x) (m.q (baseOrigin D x) m.y))
          (μ,-m.frame (Splittings.difference L m.flat μ)) (0,m.frame v) := by
    have hL : p (L.val μ) = μ := L.property μ
    have hv : p v.val = 0 := v.property
    erw [m.energy_coordinates,hL,hv,offset,m.db_vertical]
    rfl
  constructor
  · intro h w
    obtain ⟨v,rfl⟩ := m.frame.surjective w
    exact (coord v).symm.trans (h v)
  · exact fun h v => (coord v).trans (h (m.frame v))

end LocalVariation

namespace VariationAtlas

variable {ι : Type w} (a : VariationAtlas.{u,v,w} D ι)

def energyForm (x : D.total.carrier) : Form D.total.model :=
  (a.chart (a.covers x).choose x (a.covers x).choose_spec).nativeEnergyForm

theorem energyForm_eq (i : ι) (hx : x ∈ a.domain i) :
    a.energyForm x = (a.chart i x hx).nativeEnergyForm := by
  obtain ⟨c⟩ := a.overlap (a.covers x).choose i x (a.covers x).choose_spec hx
  exact c.nativeEnergyForm_eq

theorem energyForm_self (x : D.total.carrier) (u : D.total.model) : a.energyForm x u u = 0 := by
  obtain ⟨i,hx⟩ := a.covers x
  rw [a.energyForm_eq i hx, LocalVariation.nativeEnergyForm_apply, energyLeviTwoForm_self]

theorem energyForm_vertical (u v : NativeVertical D x) :
    a.energyForm x u.val v.val = (a.descend x).metric ((a.descend x).A u) v := by
  obtain ⟨i,hx⟩ := a.covers x
  rw [a.energyForm_eq i hx, a.descend_eq i hx]
  exact (a.chart i x hx).energy_vertical u v

theorem energyForm_nondegenerate (x : D.total.carrier) :
    VerticallyNondegenerate (realProjection (E := D.total.model) (B := S.model)
      D.projection x) (a.energyForm x) := by
  intro u hu h
  let v : NativeVertical D x := ⟨u,hu⟩
  have hz : v = 0 := by
    apply (a.laws x).tangent.kahler_A.nondegenerate
    intro w
    exact (a.energyForm_vertical v w).symm.trans (h w.val w.property)
  exact congrArg Subtype.val hz

theorem symplectic_orthogonal_iff (L : NativeLift D x) :
    L = (a.descend x).symplectic ↔ ∀ μ v, πR v = 0 → a.energyForm x (L.val μ) v = 0 := by
  obtain ⟨i,hx⟩ := a.covers x
  refine Iff.trans (a.symplectic_iff i hx L) ?_
  rw [a.descend_eq i hx,a.energyForm_eq i hx]
  let m := a.chart i x hx
  exact ⟨fun h μ v hv => (m.energy_lift_iff L μ).mpr (h μ) ⟨v,hv⟩,
    fun h μ => (m.energy_lift_iff L μ).mp (fun v => h μ v.val v.property)⟩

/-- Agreement with the pre-existing relative symplectic connection
construction, in every auxiliary adapted chart. -/
theorem symplectic_eq_native {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (e : TangentSequence.AdaptedChart (E := D.total.model) (B := S.model) D.projection W)
    (hx : x ∈ e.chart.source) [FiniteDimensional ℂ W] :
    letI : NormedSpace ℝ W := NormedSpace.restrictScalars ℝ ℂ W
    letI : IsScalarTower ℝ ℂ W := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    letI : FiniteDimensional ℝ W := FiniteDimensional.trans ℝ ℂ W
    (a.descend x).symplectic = nativeHorizontalLift e hx (a.energyForm x)
      (a.energyForm_nondegenerate x) := by
  letI : NormedSpace ℝ W := NormedSpace.restrictScalars ℝ ℂ W
  letI : IsScalarTower ℝ ℂ W := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI : FiniteDimensional ℝ W := FiniteDimensional.trans ℝ ℂ W
  exact nativeHorizontalLift_unique e hx (a.energyForm x) (a.energyForm_nondegenerate x)
    (a.descend x).symplectic ((a.symplectic_orthogonal_iff _).mp rfl)

end VariationAtlas

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
