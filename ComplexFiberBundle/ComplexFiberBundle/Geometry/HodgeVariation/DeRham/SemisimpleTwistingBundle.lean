import ComplexFiberBundle.Geometry.HodgeVariation.Charts.SemisimpleReconstructionOverlap

/-! # The semisimple twisting map on the native vertical tangent -/

noncomputable section

open Filter
open scoped ContDiff Manifold Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

section MarkedVertical

variable {E B X S V Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  [TopologicalSpace Y] [ChartedSpace V Y] {f : X → S}

local notation "IX" => 𝓘(ℝ,E)
local notation "IB" => 𝓘(ℝ,B)
local notation "IP" => ModelWithCorners.prod IB 𝓘(ℝ,V)
local notation "Vertical[" x "]" => TangentSequence.Vertical (E := E) (B := B) f x

/-- The fiber component of the marked tangent map identifies the native
vertical tangent with the tangent of the fixed Betti fiber. -/
def markedVerticalEquiv
    (mark : Diffeomorph IX IP X (S × Y) ω) (over : ∀ x, (mark x).1 = f x)
    (x : X) (hf : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,B) f x) :
    Vertical[x] ≃ₗ[ℝ] V := by
  let d : E →L[ℝ] (B × V) := mfderiv IX IP mark x
  let e := LinearEquiv.ofBijective d.toLinearMap (markedDerivative_bijective mark (by simp) x)
  have he (z : E) : (e z).1 = TangentSequence.projection (E := E) (B := B) f x z :=
    markedDerivative_projects mark (by simp) over x hf z
  refine {
    toFun := fun v => (e v.val).2
    invFun := fun w => ⟨e.symm (0,w),
      (he _).symm.trans (congrArg Prod.fst (e.apply_symm_apply (0,w)))⟩
    map_add' := fun v w => congrArg Prod.snd (e.map_add v.val w.val)
    map_smul' := fun r v => congrArg Prod.snd (e.map_smul r v.val)
    left_inv := ?_
    right_inv := ?_ }
  · intro v
    apply Subtype.ext
    change e.symm (0,(e v.val).2) = v.val
    erw [show ((0 : B),(e v.val).2) = e v.val from Prod.ext ((he v.val).trans v.property).symm rfl,
      e.symm_apply_apply]
  · intro w
    exact congrArg Prod.snd (e.apply_symm_apply (0,w))

/-- The full marked derivative of a native vertical vector has zero
base component. -/
theorem markedDerivative_vertical_coordinates
    (mark : Diffeomorph IX IP X (S × Y) ω) (over : ∀ x, (mark x).1 = f x)
    (x : X) (hf : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,B) f x) (v : Vertical[x]) :
    mfderiv IX IP mark x v.val = (0,markedVerticalEquiv mark over x hf v) :=
  Prod.ext ((markedDerivative_projects mark (by simp) over x hf v.val).trans v.property) rfl

/-- Pull the complex structure of the Betti fiber back to the native
vertical tangent through the actual marking derivative. -/
def markedVerticalComplexStructure
    (mark : Diffeomorph IX IP X (S × Y) ω) (over : ∀ x, (mark x).1 = f x)
    (x : X) (hf : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,B) f x) (A : V →ₗ[ℝ] V) :
    Vertical[x] →ₗ[ℝ] Vertical[x] :=
  transportEnd (markedVerticalEquiv mark over x hf) A

/-- The normalized semisimple twist using the pulled-back Betti
structure and the intrinsic Dolbeault multiplication by i. -/
def markedVerticalTwist
    (mark : Diffeomorph IX IP X (S × Y) ω) (over : ∀ x, (mark x).1 = f x)
    (x : X) (hf : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,B) f x) (A : V →ₗ[ℝ] V) :
    Vertical[x] →ₗ[ℝ] Vertical[x] :=
  HitchinTwist.twist (markedVerticalComplexStructure mark over x hf A)
    (Complex.I • (LinearMap.id : Vertical[x] →ₗ[ℝ] Vertical[x]))

end MarkedVertical

section Overlap

variable {E B X S V V' Y Y' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  [TopologicalSpace Y] [ChartedSpace V Y] [TopologicalSpace Y'] [ChartedSpace V' Y'] {f : X → S}

local notation "IX" => 𝓘(ℝ,E)
local notation "IB" => 𝓘(ℝ,B)
local notation "IP" => ModelWithCorners.prod IB 𝓘(ℝ,V)
local notation "IP'" => ModelWithCorners.prod IB 𝓘(ℝ,V')

/-- A holomorphic overlap of the marked products gives the same Betti
complex structure on the original vertical tangent. -/
theorem markedVerticalComplexStructure_eq_of_overlap
    (x : X) (hf : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,B) f x)
    (m₁ : Diffeomorph IX IP X (S × Y) ω) (m₂ : Diffeomorph IX IP' X (S × Y') ω)
    (over₁ : ∀ z, (m₁ z).1 = f z) (over₂ : ∀ z, (m₂ z).1 = f z)
    {g : B × V → B × V'} (hg : DifferentiableAt ℝ g (markedProductCoordinates m₁ x x))
    (overlap : markedProductCoordinates m₂ x =ᶠ[𝓝 x] g ∘ markedProductCoordinates m₁ x)
    (A₁ : V →ₗ[ℝ] V) (A₂ : V' →ₗ[ℝ] V')
    (holomorphic : ∀ v : V,
      (fderiv ℝ g (markedProductCoordinates m₁ x x) (0,A₁ v)).2 =
        A₂ (fderiv ℝ g (markedProductCoordinates m₁ x x) (0,v)).2) :
    markedVerticalComplexStructure m₁ over₁ x hf A₁ =
      markedVerticalComplexStructure m₂ over₂ x hf A₂ := by
  let e₁ := markedVerticalEquiv m₁ over₁ x hf
  let e₂ := markedVerticalEquiv m₂ over₂ x hf
  let dg := fderiv ℝ g (markedProductCoordinates m₁ x x)
  have relation (v : TangentSequence.Vertical (E := E) (B := B) f x) : e₂ v = (dg (0,e₁ v)).2 := by
    have eq := markedDerivative_eq_of_coordinate_germ m₁ m₂ x hg overlap v.val
    rw [markedDerivative_vertical_coordinates m₁ over₁ x hf v,
      markedDerivative_vertical_coordinates m₂ over₂ x hf v] at eq
    have coords : (0,e₂ v) = dg (0,e₁ v) := eq
    have second : ((0 : B),e₂ v).2 = (dg (0,e₁ v)).2 :=
      congrArg (fun p : B × V' => p.2) coords
    exact second
  apply LinearMap.ext
  intro v
  change transportEnd e₁ A₁ v = transportEnd e₂ A₂ v
  apply e₂.injective
  rw [transportEnd_map,relation (transportEnd e₁ A₁ v),transportEnd_map,relation v]
  exact holomorphic (e₁ v)

/-- The normalized twisting maps on a holomorphic overlap agree on
the original real vertical tangent space. -/
theorem markedVerticalTwist_eq_of_overlap
    (x : X) (hf : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,B) f x)
    (m₁ : Diffeomorph IX IP X (S × Y) ω) (m₂ : Diffeomorph IX IP' X (S × Y') ω)
    (over₁ : ∀ z, (m₁ z).1 = f z) (over₂ : ∀ z, (m₂ z).1 = f z)
    {g : B × V → B × V'} (hg : DifferentiableAt ℝ g (markedProductCoordinates m₁ x x))
    (overlap : markedProductCoordinates m₂ x =ᶠ[𝓝 x] g ∘ markedProductCoordinates m₁ x)
    (A₁ : V →ₗ[ℝ] V) (A₂ : V' →ₗ[ℝ] V')
    (holomorphic : ∀ v : V,
      (fderiv ℝ g (markedProductCoordinates m₁ x x) (0,A₁ v)).2 =
        A₂ (fderiv ℝ g (markedProductCoordinates m₁ x x) (0,v)).2) :
    markedVerticalTwist m₁ over₁ x hf A₁ = markedVerticalTwist m₂ over₂ x hf A₂ := by
  unfold markedVerticalTwist
  rw [markedVerticalComplexStructure_eq_of_overlap x hf m₁ m₂ over₁ over₂ hg overlap A₁ A₂ holomorphic]

/-- The complex-structure compatibility used for the energy form
also identifies the twists on an overlap of marked charts. -/
theorem markedVerticalTwist_eq_of_complexChartChange
    (x : X) (hf : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,B) f x)
    (m₁ : Diffeomorph IX IP X (S × Y) ω) (m₂ : Diffeomorph IX IP' X (S × Y') ω)
    (over₁ : ∀ z, (m₁ z).1 = f z) (over₂ : ∀ z, (m₂ z).1 = f z)
    {g : B × V → B × V'} (hg : DifferentiableAt ℝ g (markedProductCoordinates m₁ x x))
    (overlap : markedProductCoordinates m₂ x =ᶠ[𝓝 x] g ∘ markedProductCoordinates m₁ x)
    (I₁ I₂ : B →L[ℝ] B) (A₁ : V → V →L[ℝ] V) (A₂ : V' → V' →L[ℝ] V')
    (holomorphic : ∀ᶠ p in 𝓝 (markedProductCoordinates m₁ x x), ∀ a,
      fderiv ℝ g p ((I₁.prodMap (A₁ p.2)) a) =
        (I₂.prodMap (A₂ (g p).2)) (fderiv ℝ g p a)) :
    markedVerticalTwist m₁ over₁ x hf (A₁ (markedProductCoordinates m₁ x x).2).toLinearMap =
      markedVerticalTwist m₂ over₂ x hf (A₂ (markedProductCoordinates m₂ x x).2).toLinearMap := by
  apply markedVerticalTwist_eq_of_overlap x hf m₁ m₂ over₁ over₂ hg overlap
  intro v
  have h := congrArg (fun p : B × V' => p.2) (holomorphic.self_of_nhds (0,v))
  have atX : markedProductCoordinates m₂ x x = g (markedProductCoordinates m₁ x x) := overlap.self_of_nhds
  change (fderiv ℝ g (markedProductCoordinates m₁ x x)
    (I₁ 0,A₁ (markedProductCoordinates m₁ x x).2 v)).2 =
      A₂ (g (markedProductCoordinates m₁ x x)).2
        (fderiv ℝ g (markedProductCoordinates m₁ x x) (0,v)).2 at h
  rw [map_zero] at h
  simpa only [atX,ContinuousLinearMap.coe_coe] using h

end Overlap

section ProductOverlap

variable {E B X S V V' Y Y' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ V']
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  [TopologicalSpace Y] [ChartedSpace V Y] [TopologicalSpace Y'] [ChartedSpace V' Y']
  {f : X → S}

local notation "IX" => 𝓘(ℝ,E)
local notation "IB" => 𝓘(ℝ,B)
local notation "IP" => ModelWithCorners.prod IB 𝓘(ℝ,V)
local notation "IP'" => ModelWithCorners.prod IB 𝓘(ℝ,V')

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ V'] in
/-- On a change of marking independent of the base coordinate, compatibility
with the Betti complex structure gives compatibility with the total product
complex structure. -/
theorem prodMap_fderiv_intertwines
    {γ : V → V'} {q : B × V} (hγ : DifferentiableAt ℝ γ q.2)
    (I : B →L[ℝ] B) (A : V →L[ℝ] V) (A' : V' →L[ℝ] V')
    (fiber : ∀ v, fderiv ℝ γ q.2 (A v) = A' (fderiv ℝ γ q.2 v))
    (a : B × V) :
    fderiv ℝ (Prod.map (id : B → B) γ) q ((I.prodMap A) a) =
      (I.prodMap A') (fderiv ℝ (Prod.map (id : B → B) γ) q a) := by
  have derivative := (HasFDerivAt.prodMap q (hasFDerivAt_id (𝕜 := ℝ) q.1) hγ.hasFDerivAt).fderiv
  rw [derivative]
  exact Prod.ext rfl (fiber a.2)

/-- All three pieces of the semisimple reconstruction are intrinsic on a
marked overlap. Its transition has stationary Betti component in the base
direction, preserves the Betti complex structure, and represents the same
energy function on both sides. -/
theorem reconstruction_eq_of_stationary_marked_overlap
    (x : X) (hf : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,B) f x)
    (m₁ : Diffeomorph IX IP X (S × Y) ω) (m₂ : Diffeomorph IX IP' X (S × Y') ω)
    (over₁ : ∀ z, (m₁ z).1 = f z) (over₂ : ∀ z, (m₂ z).1 = f z)
    (L₁ L₂ : Splittings.Splitting ((TangentSequence.projection (E := E) (B := B) f x).restrictScalars ℝ))
    {γ : V → V'} {E₁ : B × V → ℝ} {E₂ : B × V' → ℝ}
    (I : B →L[ℝ] B) (A₁ : V → V →L[ℝ] V) (A₂ : V' → V' →L[ℝ] V')
    (hγ : ContDiffAt ℝ 2 γ (markedProductCoordinates m₁ x x).2)
    (overlap : markedProductCoordinates m₂ x =ᶠ[𝓝 x]
      Prod.map (id : B → B) γ ∘ markedProductCoordinates m₁ x)
    (hE₂ : ContDiffAt ℝ 2 E₂ (markedProductCoordinates m₂ x x))
    (hA₂ : DifferentiableAt ℝ A₂ (markedProductCoordinates m₂ x x).2)
    (energy : E₁ =ᶠ[𝓝 (markedProductCoordinates m₁ x x)] E₂ ∘ Prod.map (id : B → B) γ)
    (holomorphic : ∀ᶠ v in 𝓝 (markedProductCoordinates m₁ x x).2, ∀ u,
      fderiv ℝ γ v (A₁ v u) = A₂ (γ v) (fderiv ℝ γ v u))
    (n₁ : RelativeSymplectic.FiberNondegenerate (energyLeviTwoForm E₁ I A₁ (markedProductCoordinates m₁ x x)))
    (n₂ : RelativeSymplectic.FiberNondegenerate (energyLeviTwoForm E₂ I A₂ (markedProductCoordinates m₂ x x)))
    (lift₁ : ∀ b, mfderiv IX IP m₁ x (L₁.val b) =
      RelativeSymplectic.horizontalLift (energyLeviTwoForm E₁ I A₁ (markedProductCoordinates m₁ x x)) n₁ b)
    (lift₂ : ∀ b, mfderiv IX IP' m₂ x (L₂.val b) =
      RelativeSymplectic.horizontalLift (energyLeviTwoForm E₂ I A₂ (markedProductCoordinates m₂ x x)) n₂ b) :
    markedGaussManinLift m₁ (by simp) over₁ x hf = markedGaussManinLift m₂ (by simp) over₂ x hf ∧
      L₁ = L₂ ∧
      markedVerticalTwist m₁ over₁ x hf (A₁ (markedProductCoordinates m₁ x x).2).toLinearMap =
        markedVerticalTwist m₂ over₂ x hf (A₂ (markedProductCoordinates m₂ x x).2).toLinearMap := by
  let p := markedProductCoordinates m₁ x x
  let g := Prod.map (id : B → B) γ
  have hg : ContDiffAt ℝ 2 g p := contDiffAt_id.prodMap hγ
  have hγNear : ∀ᶠ z in 𝓝 p.2, DifferentiableAt ℝ γ z :=
    (hγ.eventually (by simp)).mono fun _ h => h.differentiableAt (by norm_num)
  have hol : ∀ᶠ q in 𝓝 p, ∀ a,
      fderiv ℝ g q ((I.prodMap (A₁ q.2)) a) =
        (I.prodMap (A₂ (g q).2)) (fderiv ℝ g q a) := by
    filter_upwards [continuous_snd.continuousAt.tendsto.eventually hγNear,
      continuous_snd.continuousAt.tendsto.eventually holomorphic] with q hq comm
    exact prodMap_fderiv_intertwines hq I (A₁ q.2) (A₂ (γ q.2)) comm
  refine ⟨?_,reconstructedSplittings_eq_of_markedEnergyOverlap x hf m₁ m₂ over₁ over₂
    L₁ L₂ I I A₁ A₂ hg overlap hE₂ hA₂ energy hol n₁ n₂ lift₁ lift₂,
    markedVerticalTwist_eq_of_complexChartChange x hf m₁ m₂ over₁ over₂
      (hg.differentiableAt (by norm_num)) overlap I I A₁ A₂ hol⟩
  apply Subtype.ext
  apply LinearMap.ext
  intro b
  apply eq_markedGaussManinLift_of_coordinates m₂ (by simp) over₂ x hf
  erw [markedDerivative_eq_of_coordinate_germ m₁ m₂ x (hg.differentiableAt (by norm_num)) overlap,
    markedGaussManinLift_coordinates]
  have derivative := (HasFDerivAt.prodMap p (hasFDerivAt_id (𝕜 := ℝ) p.1)
    (hγ.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  rw [derivative]
  exact Prod.ext rfl (map_zero (fderiv ℝ γ p.2))

end ProductOverlap

section Effective

variable {U : Type*} [AddCommGroup U] [Module ℝ U]

/-- Anticommuting complex structures give an effective normalized
twist, including the zero-dimensional case. -/
theorem twistEquiv_effective (A B : U →ₗ[ℝ] U)
    (hA : ∀ v, A (A v) = -v) (hB : ∀ v, B (B v) = -v)
    (anti : ∀ v, B (A v) = -(A (B v))) :
    (A = B → HitchinTwist.twistEquiv A B hA hB anti = LinearEquiv.refl ℝ U) ∧
    (Nontrivial U → A ≠ B) := by
  have distinct : Nontrivial U → A ≠ B := by
    intro h eq
    letI := h
    obtain ⟨v,hv⟩ := exists_ne (0 : U)
    have hneg : -v = v := by simpa only [eq,hB,neg_neg] using anti v
    have zero : (2 : ℝ) • v = 0 := by
      rw [two_smul,← eq_neg_iff_add_eq_zero]
      exact hneg.symm
    exact hv ((smul_eq_zero.mp zero).resolve_left (by norm_num))
  refine ⟨fun eq => ?_,distinct⟩
  letI : Subsingleton U := not_nontrivial_iff_subsingleton.mp fun h => distinct h eq
  ext v
  exact Subsingleton.elim _ _

end Effective

section Model

universe u
variable {S : ComplexManifold.{u}} {D : HiggsMorphisms.Object S} {x : D.total.carrier}
  {W V Y H K Z : Type*}
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [TopologicalSpace Y] [ChartedSpace V Y]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup K] [NormedSpace ℂ K]
  [AddCommGroup Z] [Module ℂ Z]

local notation "IX" => 𝓘(ℝ,D.total.model)
local notation "IP" => ModelWithCorners.prod 𝓘(ℝ,S.model) 𝓘(ℝ,V)
local notation "b0" => chartAt S.model (D.projection x) (D.projection x)
local notation "Vert" => TangentSequence.Vertical (E := D.total.model) (B := S.model) D.projection x

variable {energy : S.model × V → ℝ} {q : S.model → H × K → W}
  {transition : S.model → W → V} {field : S.model → S.model → W → W} {y : H × K}

/-- The frame in the reconstruction equations is the restriction of
the marked differential to the actual vertical tangent. -/
theorem reconstructionFrame_eq_markedVerticalEquiv
    (a : TangentSequence.AdaptedChart (E := D.total.model) (B := S.model) D.projection W)
    (mark : Diffeomorph IX IP D.total.carrier (S.carrier × Y) ω)
    (over : ∀ z, (mark z).1 = D.projection z)
    (hx : x ∈ a.chart.source) (c : SmoothChartAt energy q transition field Z b0 y)
    (anchor : q b0 y = (a.chart x).1)
    (transitionChart : Function.uncurry transition =ᶠ[𝓝 (b0,q b0 y)]
      fun p => chartAt V (mark x).2
        (mark (a.chart.symm (p.2,(chartAt S.model (D.projection x)).symm p.1))).2) :
    reconstructionFrame a hx c.comparison = markedVerticalEquiv mark over x (D.projection.holomorphic x) := by
  apply LinearEquiv.ext
  intro v
  have left := markedDerivative_vertical a mark over hx c anchor transitionChart v
  have right := markedDerivative_vertical_coordinates mark over x (D.projection.holomorphic x) v
  exact congrArg (fun p : S.model × V => p.2) (left.symm.trans right)

/-- The twist in the actual tangent sequence is the twist already
used by the two semisimple reconstruction formulas. -/
theorem markedVerticalTwist_eq_reconstructionTwist
    (a : TangentSequence.AdaptedChart (E := D.total.model) (B := S.model) D.projection W)
    (mark : Diffeomorph IX IP D.total.carrier (S.carrier × Y) ω)
    (over : ∀ z, (mark z).1 = D.projection z)
    (hx : x ∈ a.chart.source) (c : SmoothChartAt energy q transition field Z b0 y)
    (anchor : q b0 y = (a.chart x).1)
    (transitionChart : Function.uncurry transition =ᶠ[𝓝 (b0,q b0 y)]
      fun p => chartAt V (mark x).2
        (mark (a.chart.symm (p.2,(chartAt S.model (D.projection x)).symm p.1))).2) :
    let e := reconstructionFrame a hx c.comparison
    markedVerticalTwist mark over x (D.projection.holomorphic x) c.A.toLinearMap =
      HitchinTwist.twist (transportEnd e c.A.toLinearMap) (transportEnd e c.B.toLinearMap) := by
  intro e
  have same := reconstructionFrame_eq_markedVerticalEquiv a mark over hx c anchor transitionChart
  have dol : (Complex.I • (LinearMap.id : Vert →ₗ[ℝ] Vert)) = transportEnd e c.B.toLinearMap :=
    LinearMap.ext fun v => (transport_B a hx c v).symm
  unfold markedVerticalTwist markedVerticalComplexStructure
  rw [← same,dol]

/-- The complex structure in the model is the vertical chart
derivative of multiplication by i. -/
theorem SmoothChartAt.B_eq_marked_chart_derivative
    (c : SmoothChartAt energy q transition field Z b0 y) :
    c.B = c.comparison.toContinuousLinearMap.comp
      ((Complex.I • ContinuousLinearMap.id ℝ W).comp c.comparison.symm.toContinuousLinearMap) := by
  apply ContinuousLinearMap.ext
  intro v
  change c.B v = c.comparison (Complex.I • c.comparison.symm v)
  have h := c.B_on_chart (c.comparison.symm v)
  rw [c.comparison.apply_symm_apply] at h
  exact h

set_option maxHeartbeats 2500000 in
/-- The normalized map used in reconstruction is a real linear
isomorphism intertwining the actual Betti and Dolbeault complex
structures. It satisfies the effectiveness condition on every fiber. -/
theorem exists_effective_markedVerticalTwist
    (a : TangentSequence.AdaptedChart (E := D.total.model) (B := S.model) D.projection W)
    (mark : Diffeomorph IX IP D.total.carrier (S.carrier × Y) ω)
    (over : ∀ z, (mark z).1 = D.projection z)
    (hx : x ∈ a.chart.source) (c : SmoothChartAt energy q transition field Z b0 y)
    (anchor : q b0 y = (a.chart x).1)
    (transitionChart : Function.uncurry transition =ᶠ[𝓝 (b0,q b0 y)]
      fun p => chartAt V (mark x).2
        (mark (a.chart.symm (p.2,(chartAt S.model (D.projection x)).symm p.1))).2) :
    let JA := markedVerticalComplexStructure mark over x (D.projection.holomorphic x) c.A.toLinearMap
    let JB := Complex.I • (LinearMap.id : Vert →ₗ[ℝ] Vert)
    ∃ β : Vert ≃ₗ[ℝ] Vert,
      β.toLinearMap = markedVerticalTwist mark over x (D.projection.holomorphic x) c.A.toLinearMap ∧
      (∀ v, β (JA v) = JB (β v)) ∧
      (JA = JB → β = LinearEquiv.refl ℝ Vert) ∧
      (Nontrivial Vert → JA ≠ JB) := by
  intro JA JB
  let e := reconstructionFrame a hx c.comparison
  have relation := reconstructionFrame_eq_markedVerticalEquiv a mark over hx c anchor transitionChart
  have eA (v : Vert) : e (JA v) = c.A (e v) := by
    change e (transportEnd (markedVerticalEquiv mark over x (D.projection.holomorphic x)) c.A.toLinearMap v) = _
    rw [← relation]
    exact transportEnd_map e c.A.toLinearMap v
  have eB (v : Vert) : e (JB v) = c.B (e v) := by
    change e (Complex.I • v) = _
    rw [← transport_B a hx c]
    exact transportEnd_map e c.B.toLinearMap v
  have hA (v : Vert) : JA (JA v) = -v := by
    apply e.injective
    rw [eA,eA,c.A_square,map_neg]
  have hB (v : Vert) : JB (JB v) = -v := by
    change Complex.I • (Complex.I • v) = -v
    rw [smul_smul,Complex.I_mul_I,neg_one_smul]
  have anti (v : Vert) : JB (JA v) = -(JA (JB v)) := by
    apply e.injective
    rw [eB,eA,map_neg,eA,eB,c.anticommute]
  exact ⟨HitchinTwist.twistEquiv JA JB hA hB anti,rfl,
    HitchinTwist.twist_intertwines JA JB hA hB anti,twistEquiv_effective JA JB hA hB anti⟩

/-- Recover the native Higgs field from the two actual lifts and the
marked twisting map, which has already been shown independent of the
choice of compatible marking. -/
theorem verticalHiggs_eq_markedTwist_of_reconstructedLift
    (a : TangentSequence.AdaptedChart (E := D.total.model) (B := S.model) D.projection W)
    (mark : Diffeomorph IX IP D.total.carrier (S.carrier × Y) ω)
    (over : ∀ z, (mark z).1 = D.projection z)
    (hx : x ∈ a.chart.source) (c : SmoothChartAt energy q transition field Z b0 y)
    (anchor : q b0 y = (a.chart x).1)
    (transitionChart : Function.uncurry transition =ᶠ[𝓝 (b0,q b0 y)]
      fun p => chartAt V (mark x).2
        (mark (a.chart.symm (p.2,(chartAt S.model (D.projection x)).symm p.1))).2)
    (hθ : ∀ μ, reconstructionFrame a hx c.comparison (verticalHiggs D x μ) = c.higgsTangent μ) :
    let flat := markedGaussManinLift (E := D.total.model) (B := S.model) (V := V) (n := ω)
      mark (by simp) over x (D.projection.holomorphic x)
    let symplectic := reconstructedSymplecticLift a hx c flat
    ∀ μ, verticalHiggs D x μ = (2 * Real.sqrt 2)⁻¹ •
      markedVerticalTwist mark over x (D.projection.holomorphic x) c.A.toLinearMap
        (Splittings.difference symplectic flat μ) := by
  intro flat symplectic μ
  rw [markedVerticalTwist_eq_reconstructionTwist a mark over hx c anchor transitionChart]
  exact (markedGaussManinLift_reconstruction a mark over hx c anchor transitionChart hθ).2.2.1 μ

end Model

section SmoothCharts

variable {P W V : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Dolbeault multiplication by i in the marked coordinates, computed
from the vertical derivative of the change of chart. -/
def dolbeaultComplexStructureInMarkedCoordinates (t : W ≃L[ℝ] V) : V →L[ℝ] V :=
  t.toContinuousLinearMap.comp
    ((Complex.I • (ContinuousLinearMap.id ℝ W)).comp t.symm.toContinuousLinearMap)

variable [FiniteDimensional ℝ W]

/-- The forward twist and its inverse are as smooth as the marked
Betti complex structure and the vertical chart derivative. -/
theorem markedTwistBundleMaps_contDiffAt
    (A : P → V →L[ℝ] V) (T : P → W ≃L[ℝ] V)
    {n : WithTop ℕ∞} {p : P} (v : V)
    (hA : ContDiffAt ℝ n A p) (hT : ContDiffAt ℝ n (fun z => (T z).toContinuousLinearMap) p) :
    let B := fun z => dolbeaultComplexStructureInMarkedCoordinates (T z)
    let β := fun z => (Real.sqrt 2)⁻¹ • (ContinuousLinearMap.id ℝ V + (A z).comp (B z))
    let invβ := fun z => (Real.sqrt 2)⁻¹ • (ContinuousLinearMap.id ℝ V - (A z).comp (B z))
    ContDiffAt ℝ n (fun z : P × V => (z.1,β z.1 z.2)) (p,v) ∧
      ContDiffAt ℝ n (fun z : P × V => (z.1,invβ z.1 z.2)) (p,v) := by
  intro B β invβ
  letI : CompleteSpace W := FiniteDimensional.complete ℝ W
  have hinv : ContDiffAt ℝ n (fun z => (T z).symm.toContinuousLinearMap) p := by
    have h := (contDiffAt_map_inverse (n := n) (T p)).comp p hT
    have eq : (fun z => (T z).symm.toContinuousLinearMap) =
        ContinuousLinearMap.inverse ∘ (fun z => (T z).toContinuousLinearMap) :=
      funext fun z => (ContinuousLinearMap.inverse_equiv (T z)).symm
    rw [eq]
    exact h
  have hB : ContDiffAt ℝ n B p := hT.clm_comp (contDiffAt_const.clm_comp hinv)
  have hcomp := hA.clm_comp hB
  have hid : ContDiffAt ℝ n (fun _ : P => ContinuousLinearMap.id ℝ V) p := contDiffAt_const
  have hβ : ContDiffAt ℝ n β p := (hid.add hcomp).const_smul (Real.sqrt 2)⁻¹
  have hinvβ : ContDiffAt ℝ n invβ p := (hid.sub hcomp).const_smul (Real.sqrt 2)⁻¹
  exact ⟨contDiffAt_fst.prodMk ((hβ.comp (p,v) contDiffAt_fst).clm_apply contDiffAt_snd),
    contDiffAt_fst.prodMk ((hinvβ.comp (p,v) contDiffAt_fst).clm_apply contDiffAt_snd)⟩

/-- For an actual change of charts, the vertical frame is a block of the
differential. Its regularity follows from the regularity of the change of
charts on a neighborhood, so no separate smooth-frame assumption is
needed to apply the bundle formula. -/
theorem markedTwistBundleMaps_contDiffAt_of_chartDerivative
    (A : P × W → V →L[ℝ] V) (T : P × W → W ≃L[ℝ] V)
    {G : P × W → P × V} {n : WithTop ℕ∞} {p : P × W} (v : V)
    (hA : ContDiffAt ℝ n A p) (hG : ContDiffAt ℝ (n + 1) G p)
    (frame : ∀ᶠ z in 𝓝 p, (T z).toContinuousLinearMap =
      (ContinuousLinearMap.snd ℝ P V).comp
        ((fderiv ℝ G z).comp (ContinuousLinearMap.inr ℝ P W))) :
    let B := fun z => dolbeaultComplexStructureInMarkedCoordinates (T z)
    let β := fun z => (Real.sqrt 2)⁻¹ • (ContinuousLinearMap.id ℝ V + (A z).comp (B z))
    let invβ := fun z => (Real.sqrt 2)⁻¹ • (ContinuousLinearMap.id ℝ V - (A z).comp (B z))
    ContDiffAt ℝ n (fun z : (P × W) × V => (z.1,β z.1 z.2)) (p,v) ∧
      ContDiffAt ℝ n (fun z : (P × W) × V => (z.1,invβ z.1 z.2)) (p,v) := by
  have hDerivative := hG.fderiv_right (m := n) (by rfl : n + 1 ≤ n + 1)
  have hT := (contDiffAt_const.clm_comp (hDerivative.clm_comp contDiffAt_const)).congr_of_eventuallyEq frame
  exact markedTwistBundleMaps_contDiffAt A T v hA hT

/-- The twisting map in a marked trivialization is a smooth bundle
isomorphism. Its inverse is given by reversing the sign of the product
of the two complex structures. -/
def markedTwistBundleDiffeomorph
    (A : P → V →L[ℝ] V) (T : P → W ≃L[ℝ] V) {n : WithTop ℕ∞}
    (hA : ContDiff ℝ n A) (hT : ContDiff ℝ n (fun z => (T z).toContinuousLinearMap))
    (square : ∀ z v, A z (A z v) = -v)
    (anti : ∀ z v, dolbeaultComplexStructureInMarkedCoordinates (T z) (A z v) =
      -(A z (dolbeaultComplexStructureInMarkedCoordinates (T z) v))) :
    {e : Diffeomorph 𝓘(ℝ,P × V) 𝓘(ℝ,P × V) (P × V) (P × V) n // ∀ z, (e z).1 = z.1} := by
  let B z := dolbeaultComplexStructureInMarkedCoordinates (T z)
  have squareB (z : P) (v : V) : B z (B z v) = -v := by
    change T z (Complex.I • (T z).symm (T z (Complex.I • (T z).symm v))) = -v
    rw [(T z).symm_apply_apply,smul_smul,Complex.I_mul_I,neg_one_smul,map_neg,(T z).apply_symm_apply]
  let β (z : P) := HitchinTwist.twistEquiv (A z).toLinearMap (B z).toLinearMap (square z) (squareB z) (anti z)
  let equiv : (P × V) ≃ (P × V) :=
    { toFun := fun z => (z.1,β z.1 z.2)
      invFun := fun z => (z.1,(β z.1).symm z.2)
      left_inv := fun z => Prod.ext rfl ((β z.1).symm_apply_apply z.2)
      right_inv := fun z => Prod.ext rfl ((β z.1).apply_symm_apply z.2) }
  have smooth (p : P) (v : V) :=
    markedTwistBundleMaps_contDiffAt A T v (hA.contDiffAt (x := p)) hT.contDiffAt
  have fw : ContDiff ℝ n equiv :=
    contDiff_iff_contDiffAt.mpr fun z => (smooth z.1 z.2).1
  have bw : ContDiff ℝ n equiv.symm :=
    contDiff_iff_contDiffAt.mpr fun z => (smooth z.1 z.2).2
  exact ⟨⟨equiv,contMDiff_iff_contDiff.mpr fw,contMDiff_iff_contDiff.mpr bw⟩,fun _ => rfl⟩

end SmoothCharts

end NonlinearHodge.PaperGeometry.SemisimpleEnergy