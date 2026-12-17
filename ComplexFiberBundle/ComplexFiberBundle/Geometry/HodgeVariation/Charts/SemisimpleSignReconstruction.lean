import ComplexFiberBundle.Geometry.HodgeVariation.DeRham.SemisimpleTwistingBundle
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable

/-! # Effect of the flat derivative sign on the two reconstruction equations -/

noncomputable section

open Filter
open scoped InnerProductSpace ContDiff Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

section FlatVariation

variable {H K : Type*} [AddCommGroup H] [Module ℂ H] [AddCommGroup K] [Module ℂ K]

/-- Negating the Higgs component, including its Beltrami contraction,
conjugates the flat variation by the Cartan involution. Here the
adjoint on forms is minus the Cartan conjugation. -/
theorem flatVariation_higgs_reflection
    (adj : H ≃ₛₗ[starRingEnd ℂ] K) (h : H) (r : H × K) :
    GaugeDeformationComplex.flatVariation adj (-h) (r.1,-r.2) =
      (-adj.symm (GaugeDeformationComplex.flatVariation adj h r).2,
        -adj (GaugeDeformationComplex.flatVariation adj h r).1) := by
  let c : ℂ := -Complex.I / 2
  have star_c : (starRingEnd ℂ) c = -c := by
    apply Complex.ext <;> norm_num [c,Complex.div_re,Complex.div_im]
  have coords (w : H) (p : H × K) :
      GaugeDeformationComplex.flatVariation adj w p =
        c • (p.1 - adj.symm p.2 + w,p.2 + adj p.1 - adj w) := by
    change c • (p + gaugeConjugation adj p + (w,0) - gaugeConjugation adj (w,0)) = _
    apply Prod.ext <;> simp [gaugeConjugation,sub_eq_add_neg]
  rw [coords,coords]
  apply Prod.ext
  · change c • (r.1 - adj.symm (-r.2) + -h) = -adj.symm (c • (r.2 + adj r.1 - adj h))
    rw [adj.symm.map_smulₛₗ,star_c,neg_smul,neg_neg]
    simp only [map_sub,map_add,map_neg,adj.symm_apply_apply]
    congr 1
    abel
  · change c • (-r.2 + adj r.1 - adj (-h)) = -adj (c • (r.1 - adj.symm r.2 + h))
    rw [adj.map_smulₛₗ,star_c,neg_smul,neg_neg]
    simp only [map_sub,map_add,map_neg,adj.apply_symm_apply]
    congr 1
    abel

end FlatVariation

section HiggsReflection

variable {H K W : Type*}
  [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup K] [NormedSpace ℂ K]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- Negation of the Higgs component in configuration coordinates. -/
def configurationHiggsReflection : (H × K) →L[ℂ] H × K :=
  (ContinuousLinearMap.fst ℂ H K).prod (-ContinuousLinearMap.snd ℂ H K)

/-- The differential of the reflection on configurations carries the
nonabelian Kodaira–Spencer field to the negative field at the
reflected configuration. -/
theorem configurationField_higgs_reflection (κ : K →L[ℂ] H) (p : H × K) :
    configurationHiggsReflection (configurationField κ p) =
      -configurationField κ (configurationHiggsReflection p) := by
  apply Prod.ext <;> simp [configurationHiggsReflection,configurationField]

/-- A descended Higgs field transforms with the same sign under a
holomorphic reflection of the quotient chart. -/
theorem descendedHiggs_higgs_reflection
    (κ : K →L[ℂ] H) (p : H × K) (q : H × K → W) (reflect : W → W) (field : W → W)
    (hq : DifferentiableAt ℂ q p) (hq' : DifferentiableAt ℂ q (configurationHiggsReflection p))
    (hr : DifferentiableAt ℂ reflect (q p))
    (comparison : reflect ∘ q =ᶠ[𝓝 p] q ∘ configurationHiggsReflection)
    (descends : fderiv ℂ q p (configurationField κ p) = field (q p))
    (descends' : fderiv ℂ q (configurationHiggsReflection p)
        (configurationField κ (configurationHiggsReflection p)) = field (q (configurationHiggsReflection p))) :
    fderiv ℂ reflect (q p) (field (q p)) = -field (reflect (q p)) := by
  let R : (H × K) →L[ℂ] H × K := configurationHiggsReflection
  have ch : reflect ∘ q =ᶠ[𝓝 p] q ∘ R := comparison
  have diff := ch.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp p hr hq,fderiv_comp p hq' R.differentiableAt,R.fderiv] at diff
  change (fderiv ℂ reflect (q p)).comp (fderiv ℂ q p) =
    (fderiv ℂ q (configurationHiggsReflection p)).comp configurationHiggsReflection at diff
  have eq := DFunLike.congr_fun diff (configurationField κ p)
  have atP : reflect (q p) = q (configurationHiggsReflection p) := comparison.self_of_nhds
  simpa only [ContinuousLinearMap.comp_apply,descends,configurationField_higgs_reflection,map_neg,
    descends',atP] using eq

end HiggsReflection

section ConjugateMarking

open scoped Manifold

variable {E B X S V V' Y Y' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  [TopologicalSpace Y] [ChartedSpace V Y] [TopologicalSpace Y'] [ChartedSpace V' Y']
  {f : X → S}

local notation "IX" => 𝓘(ℝ,E)
local notation "IB" => 𝓘(ℝ,B)
local notation "IP" => ModelWithCorners.prod IB 𝓘(ℝ,V)
local notation "IP'" => ModelWithCorners.prod IB 𝓘(ℝ,V')

/-- A base-independent antiholomorphic change of marking preserves the
Gauss–Manin lift and reverses the pulled-back vertical complex
structure. This is the change of comparison induced by conjugation
on the Betti factor, once its chart germ is identified. -/
theorem markedComparison_of_conjugateChange
    (x : X) (hf : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,B) f x)
    (m₁ : Diffeomorph IX IP X (S × Y) ω) (m₂ : Diffeomorph IX IP' X (S × Y') ω)
    (over₁ : ∀ z, (m₁ z).1 = f z) (over₂ : ∀ z, (m₂ z).1 = f z)
    {γ : V → V'} (hγ : DifferentiableAt ℝ γ (markedProductCoordinates m₁ x x).2)
    (overlap : markedProductCoordinates m₂ x =ᶠ[𝓝 x]
      Prod.map (id : B → B) γ ∘ markedProductCoordinates m₁ x)
    (A₁ : V →ₗ[ℝ] V) (A₂ : V' →ₗ[ℝ] V')
    (anti : ∀ v, fderiv ℝ γ (markedProductCoordinates m₁ x x).2 (A₁ v) =
      -(A₂ (fderiv ℝ γ (markedProductCoordinates m₁ x x).2 v))) :
    markedGaussManinLift m₁ (by simp) over₁ x hf = markedGaussManinLift m₂ (by simp) over₂ x hf ∧
      markedVerticalComplexStructure m₁ over₁ x hf A₁ =
        -markedVerticalComplexStructure m₂ over₂ x hf A₂ := by
  let p := markedProductCoordinates m₁ x x
  have h := HasFDerivAt.prodMap p (hasFDerivAt_id (𝕜 := ℝ) p.1) hγ.hasFDerivAt
  refine ⟨?_,?_⟩
  · apply Subtype.ext
    apply LinearMap.ext
    intro b
    apply eq_markedGaussManinLift_of_coordinates m₂ (by simp) over₂ x hf
    erw [markedDerivative_eq_of_coordinate_germ m₁ m₂ x h.differentiableAt overlap,
      markedGaussManinLift_coordinates,h.fderiv]
    exact Prod.ext rfl (map_zero (fderiv ℝ γ p.2))
  · have antilinear (v : V) :
        (fderiv ℝ (Prod.map (id : B → B) γ) p (0,A₁ v)).2 =
          (-A₂) (fderiv ℝ (Prod.map (id : B → B) γ) p (0,v)).2 := by
      rw [h.fderiv]
      exact anti v
    rw [markedVerticalComplexStructure_eq_of_overlap x hf m₁ m₂ over₁ over₂
      h.differentiableAt overlap A₁ (-A₂) antilinear]
    apply LinearMap.ext
    intro v
    simp [markedVerticalComplexStructure,transportEnd]

end ConjugateMarking

section VerticalLevi

variable {S V : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Changing the sign of the vertical complex structure changes the
sign of the vertical Levi form, including the derivative of the
complex structure. -/
theorem productLeviForm_neg_vertical (energy : S × V → ℝ) (I : S →ₗ[ℝ] S)
    (A : V → V →L[ℝ] V) (p : S × V) (u v : V) :
    productLeviForm energy I (fun y => -(A y)) p (0,u) (0,v) =
      -productLeviForm energy I A p (0,u) (0,v) := by
  have sign (w : V) : (fun z => dCE energy I (fun y => -(A y)) z (0,w)) =
      fun z => -(dCE energy I A z (0,w)) := by
    funext z
    have negate : ((0 : S),-(A z.2 w)) = -((0 : S),A z.2 w) := by simp
    simp only [dCE,Prod.fst,Prod.snd,map_zero,ContinuousLinearMap.neg_apply,negate,map_neg,neg_neg]
  unfold productLeviForm
  rw [sign v,sign u,fderiv_fun_neg,fderiv_fun_neg]
  simp only [ContinuousLinearMap.neg_apply]
  ring

theorem hamiltonianForm_neg_structure_neg_field (A B : V →ₗ[ℝ] V) (θ v : V) :
    hamiltonianForm (-A) B (-θ) v = hamiltonianForm A B θ v := by
  simp [hamiltonianForm,map_neg]

end VerticalLevi

section Reconstruction

variable {S V W H K Z : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedSpace ℂ S] [IsScalarTower ℝ ℂ S]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup K] [NormedSpace ℂ K]
  [AddCommGroup Z] [Module ℂ Z]
  {energy : S × V → ℝ} {q : S → H × K → W} {transition : S → W → V}
  {field : S → S → W → W} {s : S} {y : H × K}
  (c : SmoothChartAt energy q transition field Z s y)

namespace SmoothChartAt

/-- The Dolbeault correction has the expected form with the opposite
Betti structure and the negated Higgs field. -/
theorem dbar_eq_for_betti_pullback (μ : S) :
    c.dbarDifference μ = c.B ((-c.A) (-c.higgsTangent μ)) := by
  simpa only [ContinuousLinearMap.neg_apply,map_neg,neg_neg] using c.dbar_eq μ

/-- With the base structure fixed, use the full Levi form for the
opposite vertical structure. Its symplectic correction is the
inverse-twist correction of the negated Higgs field. -/
theorem symplectic_correction_iff_for_betti_pullback (μ : S) (u : V) :
    (∀ v, productLeviForm energy baseJ (fun z => -(c.AFamily z))
        (s,transition s (q s y)) (μ,-u) (0,v) = 0) ↔
      u = (2 * Real.sqrt 2) • HitchinTwist.inverse (-c.A.toLinearMap) c.B.toLinearMap (-c.higgsTangent μ) := by
  let x := transition s (q s y)
  let A : V → V →L[ℝ] V := fun z => -(c.AFamily z)
  have atX : A x = -c.A := congrArg Neg.neg c.AFamily_at
  have square (v : V) : A x (A x v) = -v := by
    rw [atX]
    simpa only [ContinuousLinearMap.neg_apply,map_neg,neg_neg] using c.A_square v
  have orthogonal (v w : V) : ⟪A x v,A x w⟫_ℝ = ⟪v,w⟫_ℝ := by
    rw [atX]
    simpa only [ContinuousLinearMap.neg_apply,inner_neg_left,inner_neg_right,neg_neg] using c.A_orthogonal v w
  have fiber (v w : V) : productLeviForm energy baseJ A (s,x) (0,v) (0,w) = ⟪A x v,w⟫_ℝ := by
    change productLeviForm energy baseJ (fun z => -(c.AFamily z)) (s,x) (0,v) (0,w) = _
    rw [productLeviForm_neg_vertical,c.fiber_potential,atX]
    simp only [ContinuousLinearMap.neg_apply,inner_neg_left]
  have ham (v : V) : fderiv ℝ (c.hamiltonian μ) x v =
      hamiltonianForm (A x).toLinearMap c.B.toLinearMap (-c.higgsTangent μ) v := by
    rw [atX]
    change fderiv ℝ (c.hamiltonian μ) x v =
      hamiltonianForm (-c.A.toLinearMap) c.B.toLinearMap (-c.higgsTangent μ) v
    rw [hamiltonianForm_neg_structure_neg_field]
    exact c.ctw_hamiltonian μ v
  rw [HitchinTwist.two_sqrt_mul_inverse]
  have main := productLeviForm_reconstruction energy (c.hamiltonian μ) baseJ A c.B.toLinearMap
    s μ x u (-c.higgsTangent μ) c.energy_smooth c.AFamily_differentiable.neg (c.hamiltonian_smooth μ)
    square orthogonal fiber ham (c.ctw_energy_re μ) (c.ctw_energy_im μ)
  simpa only [atX] using! main

/-- Both corrected formulas refer to the same negated Higgs field. -/
theorem recover_from_partial_for_betti_pullback (μ : S) (u : V)
    (hu : ∀ v, productLeviForm energy baseJ (fun z => -(c.AFamily z))
        (s,transition s (q s y)) (μ,-u) (0,v) = 0) :
    -c.higgsTangent μ =
      (2 * Real.sqrt 2)⁻¹ • HitchinTwist.twist (-c.A.toLinearMap) c.B.toLinearMap u := by
  let A := -c.A.toLinearMap
  let B := c.B.toLinearMap
  have squareA (v : V) : A (A v) = -v := by
    change -c.A (-c.A v) = -v
    rw [map_neg,neg_neg,c.A_square]
  have squareB (v : V) : B (B v) = -v := by
    obtain ⟨w,rfl⟩ := c.comparison.surjective v
    change c.B (c.B (c.comparison w)) = _
    rw [c.B_on_chart,c.B_on_chart,smul_smul,Complex.I_mul_I,neg_one_smul,map_neg]
  have anti (v : V) : B (A v) = -(A (B v)) := by
    change c.B (-c.A v) = -(-c.A (c.B v))
    rw [map_neg,c.anticommute,neg_neg]
  have eq := (c.symplectic_correction_iff_for_betti_pullback μ u).mp hu
  rw [eq,map_smul,HitchinTwist.twist_inverse A B squareA squareB anti,
    inv_smul_smul₀ (by positivity : 2 * Real.sqrt 2 ≠ 0)]

/-- The complete energy form for the sign of the Betti structure
obtained by pulling back multiplication by i along the flat derivative. -/
def energyFormForBettiPullback : RelativeSymplectic.Form (S × V) :=
  energyLeviTwoForm energy (Complex.I • ContinuousLinearMap.id ℝ S)
    (fun z => -(c.AFamily z)) (s,transition s (q s y))

theorem energyFormForBettiPullback_apply (a b : S × V) :
    c.energyFormForBettiPullback a b =
      productLeviForm energy baseJ (fun z => -(c.AFamily z)) (s,transition s (q s y)) a b :=
  energyLeviTwoForm_apply energy (Complex.I • ContinuousLinearMap.id ℝ S)
    (fun z => -(c.AFamily z)) s (transition s (q s y)) a b c.energy_smooth c.AFamily_differentiable.neg

theorem energyFormForBettiPullback_nondegenerate :
    RelativeSymplectic.FiberNondegenerate c.energyFormForBettiPullback := by
  intro v zero
  have h := zero (c.A v)
  rw [c.energyFormForBettiPullback_apply,productLeviForm_neg_vertical,c.fiber_potential,c.A_orthogonal] at h
  exact inner_self_eq_zero.mp (neg_eq_zero.mp h)

/-- The symplectic horizontal lift for this form is the lift determined
by the inverse twist applied to the negated Higgs field. -/
theorem energyHorizontalLift_eq_for_betti_pullback [FiniteDimensional ℝ V] (μ : S) :
    RelativeSymplectic.horizontalLift c.energyFormForBettiPullback c.energyFormForBettiPullback_nondegenerate μ =
      (μ,-((2 * Real.sqrt 2) • HitchinTwist.inverse (-c.A.toLinearMap) c.B.toLinearMap (-c.higgsTangent μ))) := by
  let u := (2 * Real.sqrt 2) • HitchinTwist.inverse (-c.A.toLinearMap) c.B.toLinearMap (-c.higgsTangent μ)
  have h := (c.symplectic_correction_iff_for_betti_pullback μ u).mpr rfl
  have orthogonal (w : V) : c.energyFormForBettiPullback (μ,-u) (0,w) = 0 :=
    (c.energyFormForBettiPullback_apply (μ,-u) (0,w)).trans (h w)
  exact ((RelativeSymplectic.eq_horizontalLift_iff c.energyFormForBettiPullback
    c.energyFormForBettiPullback_nondegenerate (μ,-u)).mpr orthogonal).symm

end SmoothChartAt

end Reconstruction

end NonlinearHodge.PaperGeometry.SemisimpleEnergy

namespace NonlinearHodge.PaperGeometry.HiggsMorphisms

open Bundle CategoryTheory
open scoped Manifold

universe u

local notation "J(" X ")" => 𝓘(ℂ, ComplexManifold.model X)

private theorem mdifferentiableAt_neg_tangentSection
    {X : ComplexManifold.{u}} {x : X.carrier} {a : Field X}
    (h : MDifferentiableAt J(X) J(X).tangent
      (fun y => (⟨y,a y⟩ : TangentBundle J(X) X.carrier)) x) :
    MDifferentiableAt J(X) J(X).tangent
      (fun y => (⟨y,-a y⟩ : TangentBundle J(X) X.carrier)) x := by
  rw [← mdifferentiableWithinAt_univ,mdifferentiableWithinAt_totalSpace] at h ⊢
  simp only [mdifferentiableWithinAt_univ] at h ⊢
  refine ⟨h.1,h.2.neg.congr_of_eventuallyEq ?_⟩
  let t := trivializationAt X.model (TangentSpace J(X)) x
  have hx : x ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  filter_upwards [t.open_baseSet.mem_nhds hx] with y hy
  exact map_neg (t.continuousLinearEquivAt ℂ y hy) (a y)

/-- Negating a vertical holomorphic Higgs field preserves
holomorphicity and the commutation of its lifts. -/
def Object.negateTheta {S : ComplexManifold.{u}} (D : Object S) : Object S := {
  D with
  theta := fun x => -(D.theta x)
  vertical := fun x b => by
    rw [ContinuousLinearMap.neg_apply,map_neg,D.vertical,neg_zero]
  holomorphic := fun O hO v hv x hx => by
    have near : D.projection ⁻¹' O ∈ 𝓝 x :=
      (hO.preimage D.projection.holomorphic.continuous).mem_nhds hx
    have h := (D.holomorphic O hO v hv x hx).mdifferentiableAt near
    exact (mdifferentiableAt_neg_tangentSection h).mdifferentiableWithinAt
  commutation := fun O hO v w hv hw x hx => by
    have near : D.projection ⁻¹' O ∈ 𝓝 x :=
      (hO.preimage D.projection.holomorphic.continuous).mem_nhds hx
    have h₁ := (D.holomorphic O hO v hv x hx).mdifferentiableAt near
    have h₂ := (D.holomorphic O hO w hw x hx).mdifferentiableAt near
    let V₀ : Field D.total := fun y => D.theta y (v (D.projection y))
    let W₀ : Field D.total := fun y => D.theta y (w (D.projection y))
    have vneg : (fun y => (-(D.theta y)) (v (D.projection y))) = (-1 : ℂ) • V₀ := by
      funext y
      simp [V₀]
    have wneg : (fun y => (-(D.theta y)) (w (D.projection y))) = (-1 : ℂ) • W₀ := by
      funext y
      simp [W₀]
    erw [vneg,wneg,VectorField.mlieBracket_const_smul_left h₁,VectorField.mlieBracket_const_smul_right h₂]
    change (-1 : ℂ) • ((-1 : ℂ) •
      VectorField.mlieBracket J(D.total) (fun y => D.theta y (v (D.projection y)))
        (fun y => D.theta y (w (D.projection y))) x) = 0
    rw [D.commutation O hO v w hv hw x hx,smul_zero,smul_zero]
}

/-- A holomorphic involution over the base which reverses the Higgs
field identifies the two Higgs objects. -/
def Object.isoNegateThetaOfInvolution {S : ComplexManifold.{u}} (D : Object S)
    (reflect : ComplexManifold.HolomorphicMap D.total D.total)
    (over : ∀ x, D.projection (reflect x) = D.projection x)
    (involution : ∀ x, reflect (reflect x) = x)
    (intertwines : ∀ x b, mfderiv J(D.total) J(D.total) reflect x (D.theta x b) =
      -(D.theta (reflect x) b)) : D ≅ D.negateTheta where
  hom := ⟨reflect,over,intertwines⟩
  inv := ⟨reflect,over,fun x b => by
    let L : D.total.model →L[ℂ] D.total.model := mfderiv J(D.total) J(D.total) reflect x
    have h : L (D.theta x b) = -(show D.total.model from D.theta (reflect x) b) := intertwines x b
    change L (-(show D.total.model from D.theta x b)) = D.theta (reflect x) b
    rw [map_neg,h,neg_neg]⟩
  hom_inv_id := Hom.ext involution
  inv_hom_id := Hom.ext involution

end NonlinearHodge.PaperGeometry.HiggsMorphisms

