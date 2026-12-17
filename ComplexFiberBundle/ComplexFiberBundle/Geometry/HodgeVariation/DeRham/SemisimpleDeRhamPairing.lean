import ComplexFiberBundle.Geometry.Energy.SemisimpleDeRhamEnergy

/-! # A single mixed pairing recovers either side of the correspondence

The horizontal lift for the energy form can be eliminated. Testing a
candidate tangent vector against all vertical vectors gives a criterion
which can be solved uniquely either for the lift or for the Higgs value.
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

/-- The normalized twist is determined by the comparison differential
and multiplication by i on the two fibers. -/
theorem beta_formula (x : D.total.carrier) (v : NativeVertical D x) :
    G.beta h x (G.verticalEquiv h x v) =
      (Real.sqrt 2)⁻¹ • (v + G.pullI h x (Complex.I • v)) := by
  rw [G.beta_vertical,G.pullI_eq,← (a.laws x).dolbeault]
  rfl

def Pairing (x : D.total.carrier) (v : X.model) (b : NativeVertical D x) : Prop :=
  ∀ w : Vπ (G.comparison x), G.omega h (G.comparison x) v w.val =
    (2 * Real.sqrt 2) * (a.descend x).metric (Complex.I • b) (G.beta h x w)

theorem pairing_iff (x : D.total.carrier) (μ : S.model) (v : X.model) (b : NativeVertical D x)
    (hp : (dπ (G.comparison x)) v = μ) :
    G.Pairing h x v b ↔ v = (G.symplecticLift h x).val μ +
      (2 * Real.sqrt 2) • ((G.beta h x).symm b).val := by
  let k := (G.beta h x).symm b
  let c : X.model := (2 * Real.sqrt 2) • k.val
  have p : (dπ (G.comparison x)) (v - c) = μ := by
    have pc : (dπ (G.comparison x)) c = 0 := by
      unfold c
      rw [LinearMap.map_smul_of_tower,show (dπ (G.comparison x)) k.val = 0 from k.property,smul_zero]
    erw [map_sub,hp,pc,sub_zero]
  have eq (w : Vπ (G.comparison x)) : G.omega h (G.comparison x) c w.val =
      (2 * Real.sqrt 2) * (a.descend x).metric (Complex.I • b) (G.beta h x w) := by
    change G.omega h (G.comparison x) ((2 * Real.sqrt 2) • (show X.model from k.val)) w.val = _
    erw [map_smul,ContinuousLinearMap.smul_apply,G.omega_vertical h x k w,map_smul,
      show G.beta h x k = b from (G.beta h x).apply_symm_apply b]
    rfl
  change G.Pairing h x v b ↔ v = (show X.model from (G.symplecticLift h x).val μ) + c
  rw [← sub_eq_iff_eq_add]
  refine Iff.trans ?_ (G.symplectic_iff h x μ (v - c)).symm
  rw [and_iff_right p]
  unfold Pairing
  apply forall_congr'
  intro w
  erw [map_sub,ContinuousLinearMap.sub_apply,sub_eq_zero,eq]

/-- The energy form and the Higgs field determine the flat lift uniquely. -/
theorem connection_iff (x : D.total.carrier) (μ : S.model) (v : X.model) :
    v = (τ (G.comparison x)).val μ ↔
      (dπ (G.comparison x)) v = μ ∧ G.Pairing h x v (verticalHiggs D x μ) := by
  constructor
  · intro e
    rw [e]
    have hp := (τ (G.comparison x)).property μ
    exact ⟨hp,(G.pairing_iff h x μ _ _ hp).mpr (G.recover_connection h x μ)⟩
  · rintro ⟨hp,hp'⟩
    exact ((G.pairing_iff h x μ _ _ hp).mp hp').trans (G.recover_connection h x μ).symm

/-- The same pairing with the prescribed flat lift determines the Higgs value uniquely. -/
theorem higgs_iff (x : D.total.carrier) (μ : S.model) (b : NativeVertical D x) :
    b = verticalHiggs D x μ ↔ G.Pairing h x ((τ (G.comparison x)).val μ) b := by
  rw [G.pairing_iff h x μ _ _ ((τ (G.comparison x)).property μ)]
  constructor
  · rintro rfl
    exact G.recover_connection h x μ
  · intro he
    have cancel (u v w : X.model)
        (hvw : u + (2 * Real.sqrt 2) • v = u + (2 * Real.sqrt 2) • w) : v = w :=
      (smul_right_injective _ (by positivity : 2 * Real.sqrt 2 ≠ 0)) (add_left_cancel hvw)
    apply (G.beta h x).symm.injective
    apply Subtype.ext
    exact cancel _ _ _ (he.symm.trans (G.recover_connection h x μ))

end DeRhamComparison

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
