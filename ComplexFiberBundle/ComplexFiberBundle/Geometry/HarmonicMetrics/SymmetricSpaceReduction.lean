import ComplexFiberBundle.Geometry.HarmonicMetrics.HarmonicTargetMap
import ComplexFiberBundle.Geometry.HarmonicMetrics.PrincipalAssociatedFunctor
import ComplexFiberBundle.Geometry.PrincipalBundles.PrincipalGaugeExtension

/-! # The symmetric-space map of a common harmonic reduction, Proposition 5.22 -/

noncomputable section

open Complex Filter
open scoped Manifold Topology

namespace NonlinearHodge.PaperGeometry.HarmonicReduction

open AdmissiblePresentations SimpsonReduction

universe u v

local notation "J(" X ")" => 𝓘(ℂ,ComplexManifold.model X)

local instance symmetricSpaceRealModel (X : ComplexManifold.{u}) : NormedSpace ℝ X.model :=
  NormedSpace.restrictScalars ℝ ℂ X.model

local instance symmetricSpaceTowerModel (X : ComplexManifold.{u}) : IsScalarTower ℝ ℂ X.model :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

variable {H G : ComplexManifold.{u}} [Group H.carrier] [Group G.carrier]
  {K : Submodule ℝ H.model} {M : Submodule ℝ G.model}
  {Y Z : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The translate of the exponential curve in a homogeneous space. -/
def cartanCurve (C : CompactSubgroupAt H K) (exp : H.model → H.carrier)
    (a : H.carrier) (x : H.model) (t : ℝ) : H.carrier ⧸ C.subgroup :=
  QuotientGroup.mk (a * exp (t • x))

/-- A coordinate chart of the symmetric space, centered at the coset of
the chosen representative. The symmetric-space geodesic formula and
the identification of the tangent with the imaginary compact form are
the geometric input. -/
structure CartanChartAt (C : CompactSubgroupAt H K) (exp : H.model → H.carrier) (a : H.carrier)
    (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  toCoordinates : (H.carrier ⧸ C.subgroup) → Y
  fromCoordinates : Y → H.carrier ⧸ C.subgroup
  christoffel : Y →L[ℝ] Y →L[ℝ] Y
  torsionFree (u v : Y) : christoffel u v = christoffel v u
  inverse (x : K) : fromCoordinates ∘ toCoordinates ∘ cartanCurve C exp a (I • x.val)
    =ᶠ[𝓝 0] cartanCurve C exp a (I • x.val)
  smooth (x : K) : ContDiffAt ℝ 2 (toCoordinates ∘ cartanCurve C exp a (I • x.val)) 0
  geodesic (x : K) : GeodesicAt (fun u v => christoffel u v)
    (toCoordinates ∘ cartanCurve C exp a (I • x.val)) 0
  velocity : ∀ v : Y, ∃ x : K, fderiv ℝ (toCoordinates ∘ cartanCurve C exp a (I • x.val)) 0 1 = v

variable {C : CompactSubgroupAt H K} {D : CompactSubgroupAt G M}
  {expH : H.model → H.carrier} {expG : G.model → G.carrier} {a : H.carrier}

/-- The center of the coordinate chart is the coordinate of the chosen coset. -/
def CartanChartAt.center (P : CartanChartAt C expH a Y) : Y :=
  P.toCoordinates (QuotientGroup.mk a)

variable (p : H.carrier →* G.carrier) (c : G.carrier)
  (hc : Set.MapsTo (inCompactFrame p c) C.subgroup D.subgroup)

local notation "F" => adjustedExtensionOnCosets p c (fun _ hx => hc hx)
local notation "d" => (mfderiv J(H) J(G) (inCompactFrame p c) 1 :
  H.model →L[ℂ] G.model)

include hc in
/-- The adjusted coset map carries each translated exponential curve
to the corresponding one in the endpoint. -/
theorem adjustedExtensionOnCosets_cartanCurve
    (expNaturality : ∀ x, inCompactFrame p c (expH x) = expG (d x))
    (x : H.model) :
    F ∘ cartanCurve C expH a x = cartanCurve D expG (p a * c⁻¹) (d x) := by
  funext t
  change QuotientGroup.mk (p (a * expH (t • x)) * c⁻¹) =
    QuotientGroup.mk (p a * c⁻¹ * expG (t • d x))
  have scalar : d (t • x) = t • d x := (ContinuousLinearMap.restrictScalars ℝ d).map_smul t x
  rw [← scalar,← expNaturality]
  simp [inCompactFrame, mul_assoc]

variable (P : CartanChartAt C expH a Y) (Q : CartanChartAt D expG (p a * c⁻¹) Z)

/-- The coordinate expression of the adjusted map on homogeneous spaces. -/
def adjustedExtensionCoordinates : Y → Z :=
  Q.toCoordinates ∘ F ∘ P.fromCoordinates

/-- The local expression of the adjusted coset map preserves the
Levi-Civita connections. It can be checked on the exponential curves
whose velocities fill the tangent space. -/
theorem adjustedExtensionOnCosets_affine
    (expZero : expH 0 = 1)
    (expNaturality : ∀ x, inCompactFrame p c (expH x) = expG (d x))
    (hol : MDifferentiableAt J(H) J(G) (inCompactFrame p c) 1)
    (smooth : ContDiffAt ℝ 2 (adjustedExtensionCoordinates p c hc P Q) P.center)
    (u v : Y) :
    let g := adjustedExtensionCoordinates p c hc P Q
    fderiv ℝ (fderiv ℝ g) P.center u v +
      Q.christoffel (fderiv ℝ g P.center u) (fderiv ℝ g P.center v) =
        fderiv ℝ g P.center (P.christoffel u v) := by
  refine affine_of_geodesics P.christoffel Q.christoffel P.torsionFree Q.torsionFree _ _ smooth ?_ u v
  intro v
  obtain ⟨x,hx⟩ := P.velocity v
  let γ := P.toCoordinates ∘ cartanCurve C expH a (I • x.val)
  have γzero : γ 0 = P.center := by simp [γ,cartanCurve,CartanChartAt.center,expZero]
  let z : M := ⟨d x.val, C.derivative_mem D hol (by simp [inCompactFrame]) hc _ x.property⟩
  have dz : d (I • x.val) = I • z.val := map_smul d I x.val
  have expCurve := adjustedExtensionOnCosets_cartanCurve (a := a) p c hc expNaturality (I • x.val)
  rw [dz] at expCurve
  have same : adjustedExtensionCoordinates p c hc P Q ∘ γ =ᶠ[𝓝 0]
      Q.toCoordinates ∘ cartanCurve D expG (p a * c⁻¹) (I • z.val) := by
    filter_upwards [P.inverse x] with t ht
    have eqt := congrFun expCurve t
    change Q.toCoordinates (F (P.fromCoordinates (γ t))) = _
    change P.fromCoordinates (γ t) = cartanCurve C expH a (I • x.val) t at ht
    exact congrArg Q.toCoordinates ((congrArg F ht).trans eqt)
  exact ⟨γ, γzero, hx, P.smooth x, P.geodesic x, (Q.geodesic z).congr same⟩

variable {B : Type v} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- The induced endpoint reduction is harmonic in the corresponding
local charts. The coordinate Christoffel identity is supplied by the
symmetric-space geodesics of the actual coset map. -/
theorem tension_adjustedExtensionOnCosets {ι : Type*} [Fintype ι]
    (frame : ι → B) (metric : ι → ι → ℝ) (ΓB : B → B → B)
    (h : B → Y) (b : B) (center : h b = P.center) (hh : ContDiffAt ℝ 2 h b)
    (expZero : expH 0 = 1)
    (expNaturality : ∀ x, inCompactFrame p c (expH x) = expG (d x))
    (hol : MDifferentiableAt J(H) J(G) (inCompactFrame p c) 1)
    (smooth : ContDiffAt ℝ 2 (adjustedExtensionCoordinates p c hc P Q) P.center)
    (harmonic : tension frame metric ΓB (fun u v => P.christoffel u v) h b = 0) :
    tension frame metric ΓB (fun u v => Q.christoffel u v)
      (adjustedExtensionCoordinates p c hc P Q ∘ h) b = 0 := by
  apply tension_comp frame metric ΓB _ _ h _ b hh (center.symm ▸ smooth) _ harmonic
  rw [center]
  exact adjustedExtensionOnCosets_affine p c hc P Q expZero expNaturality hol smooth

/-- The adjusted reduction itself has zero tension in the endpoint
chart. The equality with the coordinate composition is needed only
near the domain point. -/
theorem tension_adjustedReduction {ι : Type*} [Fintype ι]
    (frame : ι → B) (metric : ι → ι → ℝ) (ΓB : B → B → B)
    (h : B → H.carrier ⧸ C.subgroup) (b : B)
    (center : P.toCoordinates (h b) = P.center)
    (localInverse : P.fromCoordinates ∘ P.toCoordinates ∘ h =ᶠ[𝓝 b] h)
    (hh : ContDiffAt ℝ 2 (P.toCoordinates ∘ h) b)
    (expZero : expH 0 = 1)
    (expNaturality : ∀ x, inCompactFrame p c (expH x) = expG (d x))
    (hol : MDifferentiableAt J(H) J(G) (inCompactFrame p c) 1)
    (smooth : ContDiffAt ℝ 2 (adjustedExtensionCoordinates p c hc P Q) P.center)
    (harmonic : tension frame metric ΓB (fun u v => P.christoffel u v) (P.toCoordinates ∘ h) b = 0) :
    tension frame metric ΓB (fun u v => Q.christoffel u v) (Q.toCoordinates ∘ F ∘ h) b = 0 := by
  have coordinates : adjustedExtensionCoordinates p c hc P Q ∘ P.toCoordinates ∘ h
      =ᶠ[𝓝 b] Q.toCoordinates ∘ F ∘ h :=
    localInverse.fun_comp (Q.toCoordinates ∘ F)
  rw [← tension_congr frame metric ΓB (fun u v => Q.christoffel u v) coordinates]
  exact tension_adjustedExtensionOnCosets p c hc P Q frame metric ΓB _ b center hh
    expZero expNaturality hol smooth harmonic

end NonlinearHodge.PaperGeometry.HarmonicReduction
