import ComplexFiberBundle.Geometry.HarmonicMetrics.SimpsonIndependence
import ComplexFiberBundle.Geometry.ChernConnections.ChernManifoldTransition
import ComplexFiberBundle.Geometry.FlatBundles.HolomorphicMonodromy

/-! # Simpson coefficients under extension of a principal reduction -/

noncomputable section

open Complex Filter
open scoped Manifold Topology

namespace NonlinearHodge.PaperGeometry.SimpsonReduction

universe u

local notation "J(" M ")" => 𝓘(ℂ,ComplexManifold.model M)
local notation "I(" M ")" => 𝓘(ℝ,ComplexManifold.model M)

local instance gaugeExtensionRealModel (M : ComplexManifold.{u}) : NormedSpace ℝ M.model :=
  NormedSpace.restrictScalars ℝ ℂ M.model
local instance gaugeExtensionTowerModel (M : ComplexManifold.{u}) : IsScalarTower ℝ ℂ M.model :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

variable {S H G : ComplexManifold.{u}} [Group H.carrier] [Group G.carrier]

/-- A compact subgroup in adapted real charts at the identity. The model
is its Lie algebra, identified by the derivative of the inclusion. The
retraction is only required to fix subgroup points near the identity. -/
structure CompactSubgroupAt (H : ComplexManifold.{u}) [Group H.carrier]
    (K : Submodule ℝ H.model) where
  subgroup : Subgroup H.carrier
  [charts : ChartedSpace K subgroup]
  inclusion : HasMFDerivAt 𝓘(ℝ,K) I(H) (Subtype.val : subgroup → H.carrier)
    (1 : subgroup) K.subtypeL
  retract : H.carrier → subgroup
  retract_smooth : MDifferentiableAt I(H) 𝓘(ℝ,K) retract 1
  retract_on_subgroup : ∀ᶠ h in 𝓝 (1 : H.carrier),
    h ∈ subgroup → (retract h).val = h

attribute [instance] CompactSubgroupAt.charts

/-- A holomorphic map taking one compact subgroup into the other
restricts to a real differentiable map of the compact subgroups. -/
theorem CompactSubgroupAt.restriction_differentiable
    {K : Submodule ℝ H.model} {M : Submodule ℝ G.model}
    (C : CompactSubgroupAt H K) (D : CompactSubgroupAt G M)
    {f : H.carrier → G.carrier} (hf : MDifferentiableAt J(H) J(G) f 1)
    (one : f 1 = 1) (maps : Set.MapsTo f C.subgroup D.subgroup) :
    MDifferentiableAt 𝓘(ℝ,K) 𝓘(ℝ,M) (fun h : C.subgroup => (⟨f h.val, maps h.property⟩ : D.subgroup))
      (1 : C.subgroup) := by
  let F : C.subgroup → G.carrier := f ∘ Subtype.val
  have Fone : F 1 = 1 := one
  have hd : MDifferentiableAt 𝓘(ℝ,K) I(G) F 1 :=
    (ChernConnection.mfderiv_real_of_holomorphic hf).mdifferentiableAt.comp (1 : C.subgroup)
      C.inclusion.mdifferentiableAt
  apply (D.retract_smooth.comp_of_eq (1 : C.subgroup) hd Fone).congr_of_eventuallyEq
  have H := hd.continuousAt.tendsto
  rw [Fone] at H
  filter_upwards [H.eventually D.retract_on_subgroup] with h hh
  exact Subtype.ext (hh (maps h.property)).symm

/-- The derivative at the identity preserves the compact real forms.
This follows from the differentiated square of subgroup inclusions. -/
theorem CompactSubgroupAt.derivative_mem
    {K : Submodule ℝ H.model} {M : Submodule ℝ G.model}
    (C : CompactSubgroupAt H K) (D : CompactSubgroupAt G M)
    {f : H.carrier → G.carrier} (hf : MDifferentiableAt J(H) J(G) f 1)
    (one : f 1 = 1) (maps : Set.MapsTo f C.subgroup D.subgroup)
    (z : H.model) (hz : z ∈ K) :
    mfderiv J(H) J(G) f 1 z ∈ M := by
  let g : C.subgroup → D.subgroup := fun h => ⟨f h.val, maps h.property⟩
  have gone : g 1 = 1 := Subtype.ext one
  have hg : MDifferentiableAt 𝓘(ℝ,K) 𝓘(ℝ,M) g 1 := C.restriction_differentiable D hf one maps
  have dD : HasMFDerivAt 𝓘(ℝ,M) I(G) (Subtype.val : D.subgroup → G.carrier) (g 1)
      M.subtypeL := gone ▸ D.inclusion
  have d₁ := dD.comp (1 : C.subgroup) hg.hasMFDerivAt
  have d₂ := (ChernConnection.mfderiv_real_of_holomorphic hf).comp (1 : C.subgroup) C.inclusion
  have derivatives := d₂.mfderiv.symm.trans d₁.mfderiv
  have e := DFunLike.congr_fun derivatives (⟨z,hz⟩ : K)
  exact e ▸ (mfderiv 𝓘(ℝ,K) 𝓘(ℝ,M) g 1 ⟨z,hz⟩).property

/-- The coefficient of the flat horizontal lift in a smooth principal
frame. The frame is written by its gauge in a flat trivialization. -/
def flatGaugeCoefficient (g : S.carrier → H.carrier) (s : S.carrier) : S.model →ₗ[ℝ] H.model :=
  -(mfderiv I(S) I(H) (fun t => (g s)⁻¹ * g t) s).toLinearMap


/-- In the gauge chart (s,h) ↦ (s,g(s)h), the vector with the
flat gauge coefficient pushes forward to the original flat horizontal
vector. This identifies the sign and the choice of left translation. -/
theorem flatGaugeCoefficient_pushes_flat
    (mulSmooth : MDifferentiable (I(H).prod I(H)) I(H)
      (fun q : H.carrier × H.carrier => q.1 * q.2))
    (g : S.carrier → H.carrier) (s : S.carrier)
    (hg : MDifferentiableAt I(S) I(H) g s) (v : S.model) :
    (show (S.model × H.model) →L[ℝ] (S.model × H.model) from mfderiv
      (I(S).prod I(H)) (I(S).prod I(H)) (fun q : S.carrier × H.carrier => (q.1,g q.1 * q.2))
      (s,(1 : H.carrier))) (v,flatGaugeCoefficient g s v) = (v,0) := by
  let m (q : S.carrier × H.carrier) := g q.1 * q.2
  have hg₁ : MDifferentiableAt (I(S).prod I(H)) I(H) (fun q : S.carrier × H.carrier => g q.1)
      (s,(1 : H.carrier)) := hg.comp (s,(1 : H.carrier)) mdifferentiableAt_fst
  have hm : MDifferentiableAt (I(S).prod I(H)) I(H) m (s,(1 : H.carrier)) :=
    (mulSmooth _).comp (s,(1 : H.carrier)) (hg₁.prodMk mdifferentiableAt_snd)
  have hf₁ : MDifferentiableAt (I(S).prod I(H)) I(S) Prod.fst (s,(1 : H.carrier)) :=
    mdifferentiableAt_fst
  have heq := hf₁.mfderiv_prod hm
  rw [mfderiv_fst] at heq
  change (show (S.model × H.model) →L[ℝ] (S.model × H.model) from mfderiv
      (I(S).prod I(H)) (I(S).prod I(H)) (fun q : S.carrier × H.carrier => (q.1,m q))
      (s,(1 : H.carrier))) (v,flatGaugeCoefficient g s v) = _
  dsimp only
  rw [heq]
  refine Prod.ext ?_ ?_
  · rfl
  · have hrow := mfderiv_prod_eq_add_apply (v :=
        (show TangentSpace (I(S).prod I(H)) (s,(1 : H.carrier)) from (v,flatGaugeCoefficient g s v))) hm
    let D : S.model →L[ℝ] H.model := mfderiv I(S) I(H) g s
    let U : S.model →L[ℝ] H.model := mfderiv I(S) I(H) (fun t => (g s)⁻¹ * g t) s
    let L : H.model →L[ℝ] H.model := mfderiv I(H) I(H) (fun h : H.carrier => g s * h) 1
    have hmul (k : H.carrier) :
        MDifferentiable I(H) I(H) (fun h : H.carrier => k * h) :=
      fun h => (mulSmooth _).comp h (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
    have hd : MDifferentiableAt I(S) I(H) (fun t => (g s)⁻¹ * g t) s :=
      (hmul (g s)⁻¹ (g s)).comp s hg
    have eq : (fun h : H.carrier => g s * h) ∘ (fun t => (g s)⁻¹ * g t) = g := by
      funext t
      simp [Function.comp_apply,mul_assoc]
    have he := mfderiv_comp_apply_of_eq s (hmul (g s) 1) hd (inv_mul_cancel (g s)) v
    rw [eq] at he
    have hl : L (U v) = D v := he.symm
    have hright : (fun t : S.carrier => m (t,1)) = g := funext fun t => mul_one _
    change (show (S.model × H.model) →L[ℝ] H.model from
      mfderiv (I(S).prod I(H)) I(H) m (s,(1 : H.carrier))) (v,flatGaugeCoefficient g s v) = 0
    change _ = (show S.model →L[ℝ] H.model from mfderiv I(S) I(H) (fun t : S.carrier => m (t,1)) s) v +
      L (-(U v)) at hrow
    rw [hright,map_neg,hl,add_neg_cancel] at hrow
    exact hrow

/-- The homomorphism written in the endpoint compact frame. -/
def inCompactFrame (p : H.carrier →* G.carrier) (c : G.carrier) (h : H.carrier) : G.carrier :=
  c * p h * c⁻¹

/-- The extend-and-adjust operation on a smooth gauge. -/
def extendedGauge (p : H.carrier →* G.carrier) (c : G.carrier)
    (g : S.carrier → H.carrier) (s : S.carrier) : G.carrier :=
  p (g s) * c⁻¹

/-- The adjustment by a constant on the endpoint frame is accounted
for by the adjoint factor in the derivative at the identity. -/
theorem flatGaugeCoefficient_extension (p : H.carrier →* G.carrier) (c : G.carrier)
    (g : S.carrier → H.carrier) (s : S.carrier)
    (hg : MDifferentiableAt I(S) I(H) (fun t => (g s)⁻¹ * g t) s)
    (hp : MDifferentiableAt J(H) J(G) (inCompactFrame p c) 1) :
    flatGaugeCoefficient (extendedGauge p c g) s =
      ((show H.model →L[ℂ] G.model from mfderiv J(H) J(G) (inCompactFrame p c) 1).restrictScalars
        ℝ).toLinearMap.comp (flatGaugeCoefficient g s) := by
  have eq : (fun t => (extendedGauge p c g s)⁻¹ * extendedGauge p c g t) =
      inCompactFrame p c ∘ (fun t => (g s)⁻¹ * g t) := by
    funext t
    simp only [extendedGauge,inCompactFrame,Function.comp_apply,map_mul,map_inv,mul_inv_rev,inv_inv]
    simp only [mul_assoc]
  let D : H.model →L[ℂ] G.model := mfderiv J(H) J(G) (inCompactFrame p c) 1
  have hp' := ChernConnection.mfderiv_real_of_holomorphic hp
  ext v
  have hd := mfderiv_comp_apply_of_eq s hp'.mdifferentiableAt hg (inv_mul_cancel (g s)) v
  rw [← eq, hp'.mfderiv] at hd
  let U : S.model →L[ℝ] H.model := mfderiv I(S) I(H) (fun t => (g s)⁻¹ * g t) s
  change -((mfderiv I(S) I(G) (fun t => (extendedGauge p c g s)⁻¹ * extendedGauge p c g t) s) v) =
    (D.restrictScalars ℝ) (-(U v))
  rw [map_neg]
  exact congrArg Neg.neg hd

/-- Smoothness of the original gauge gives the derivative of its
identity-centered form. -/
theorem differentiableAt_centeredGauge
    (mulHol : MDifferentiable (J(H).prod J(H)) J(H)
      (fun q : H.carrier × H.carrier => q.1 * q.2))
    (g : S.carrier → H.carrier) (s : S.carrier) (hg : MDifferentiableAt I(S) I(H) g s) :
    MDifferentiableAt I(S) I(H) (fun t => (g s)⁻¹ * g t) s := by
  have hm : MDifferentiableAt J(H) J(H) (fun x : H.carrier => (g s)⁻¹ * x) (g s) :=
    (mulHol _).comp (g s) (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  exact (ChernConnection.mfderiv_real_of_holomorphic hm).mdifferentiableAt.comp s hg

/-- In the two compact frames the two Simpson coefficients are related
by the same infinitesimal homomorphism as the flat coefficient. -/
theorem simpson_pair_extended_gauge
    (p : H.carrier →* G.carrier) (c : G.carrier) (g : S.carrier → H.carrier) (s : S.carrier)
    (hg : MDifferentiableAt I(S) I(H) (fun t => (g s)⁻¹ * g t) s)
    (hp : MDifferentiableAt J(H) J(G) (inCompactFrame p c) 1)
    (K : Submodule ℝ H.model) (M : Submodule ℝ G.model)
    (d : ∀ a : K, I • a.val ∈ K → a = 0) (ds : Function.Surjective (ChernConnection.sumMap K))
    (e : ∀ a : M, I • a.val ∈ M → a = 0) (es : Function.Surjective (ChernConnection.sumMap M))
    (preserves : ∀ z ∈ K, mfderiv J(H) J(G) (inCompactFrame p c) 1 z ∈ M)
    (b : S.model) :
    let L : H.model →L[ℂ] G.model := mfderiv J(H) J(G) (inCompactFrame p c) 1
    let A := flatGaugeCoefficient g s
    let A' := flatGaugeCoefficient (extendedGauge p c g) s
    (plus (selfAdjointPart M e es A') b, minus (unitaryPart M e es A') b) =
      (L (plus (selfAdjointPart K d ds A) b), L (minus (unitaryPart K d ds A) b)) := by
  dsimp only
  rw [flatGaugeCoefficient_extension p c g s hg hp]
  exact simpson_pair_transport K M d ds e es
    ((show H.model →L[ℂ] G.model from mfderiv J(H) J(G) (inCompactFrame p c) 1).toLinearMap)
      preserves (flatGaugeCoefficient g s) b


/-- After applying the actual fiber action, the two endpoint
coefficients are the derivatives of the common principal orbits. -/
theorem associated_simpson_pair_extended_gauge
    {Y : ComplexManifold.{u}} [MulAction G.carrier Y.carrier] (y : Y.carrier)
    (hact : MDifferentiableAt J(G) J(Y) (fun k : G.carrier => k • y) 1)
    (p : H.carrier →* G.carrier) (c : G.carrier) (g : S.carrier → H.carrier) (s : S.carrier)
    (hg : MDifferentiableAt I(S) I(H) (fun t => (g s)⁻¹ * g t) s)
    (hp : MDifferentiableAt J(H) J(G) (inCompactFrame p c) 1)
    (K : Submodule ℝ H.model) (M : Submodule ℝ G.model)
    (d : ∀ a : K, I • a.val ∈ K → a = 0) (ds : Function.Surjective (ChernConnection.sumMap K))
    (e : ∀ a : M, I • a.val ∈ M → a = 0) (es : Function.Surjective (ChernConnection.sumMap M))
    (preserves : ∀ z ∈ K, mfderiv J(H) J(G) (inCompactFrame p c) 1 z ∈ M)
    (b : S.model) :
    let L : G.model →L[ℂ] Y.model := mfderiv J(G) J(Y) (fun k : G.carrier => k • y) 1
    let O : H.model →L[ℂ] Y.model :=
      mfderiv J(H) J(Y) (fun h : H.carrier => inCompactFrame p c h • y) 1
    let A := flatGaugeCoefficient g s
    let A' := flatGaugeCoefficient (extendedGauge p c g) s
    (L (plus (selfAdjointPart M e es A') b), L (minus (unitaryPart M e es A') b)) =
      (O (plus (selfAdjointPart K d ds A) b), O (minus (unitaryPart K d ds A) b)) := by
  let L : G.model →L[ℂ] Y.model := mfderiv J(G) J(Y) (fun k : G.carrier => k • y) 1
  let M₀ : H.model →L[ℂ] G.model := mfderiv J(H) J(G) (inCompactFrame p c) 1
  let A := flatGaugeCoefficient g s
  let A' := flatGaugeCoefficient (extendedGauge p c g) s
  have h := simpson_pair_extended_gauge p c g s hg hp K M d ds e es preserves b
  have he : inCompactFrame p c 1 = 1 := by simp [inCompactFrame]
  have ho (v : H.model) :
      mfderiv J(H) J(Y) (fun h : H.carrier => inCompactFrame p c h • y) 1 v = L (M₀ v) :=
    mfderiv_comp_apply_of_eq 1 hact hp he v
  change (L (plus (selfAdjointPart M e es A') b), L (minus (unitaryPart M e es A') b)) = _
  exact (congrArg (fun q : G.model × G.model => (L q.1,L q.2)) h).trans
    (Prod.ext (ho (plus (selfAdjointPart K d ds A) b)).symm
      (ho (minus (unitaryPart K d ds A) b)).symm)

end NonlinearHodge.PaperGeometry.SimpsonReduction

