import ComplexFiberBundle.Geometry.PeriodMaps.ImageMorphism
import ComplexFiberBundle.Geometry.PeriodMaps.FirstImageSections

noncomputable section
open Filter Topology TopologicalSpace Set
open scoped Manifold TensorProduct
open NonlinearHodge.PaperGeometry.Submersion
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

variable {S X T : Type} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace T]
  {f : X → S} {g : T → S}
  (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace F T]

open TensorProduct

open LocalSheaf

section Isomorphisms
variable {R D B : S → Type} [∀ x, CommRing (R x)]
  [∀ x, AddCommGroup (D x)] [∀ x, Module (R x) (D x)]
  [∀ x, AddCommGroup (B x)] [∀ x, Module (R x) (B x)]
  {PR : Reg R} {PD : Reg D} {PB : Reg B} {e : ∀ x, D x ≃ₗ[R x] B x}

/-- A sheaf isomorphism specified by its linear equivalences on stalks.
The source and target must have all the displayed stalks, and the two
directions must preserve sections over arbitrary opens. -/
structure Realizes (PR : Reg R) (PD : Reg D) (PB : Reg B)
    (e : ∀ x, D x ≃ₗ[R x] B x) : Prop where
  ring : RingReg PR
  source : ModuleReg PR PD
  target : ModuleReg PR PB
  sourceGood : Good PD
  targetGood : Good PB
  criterion : ∀ x u, PD x u ↔ PB x (fun y => e y (u y))

theorem realize (r : RingReg PR) (b : ModuleReg PR PB)
    (h : Good PB) (e : ∀ x, D x ≃ₗ[R x] B x)
    (he : ∀ x u, PD x u ↔ PB x (fun y => e y (u y))) : Realizes PR PD PB e := by
  refine ⟨r,?_,b,good_of_equiv h (fun x => (e x).toEquiv) he,h,he⟩
  constructor
  · intro x
    apply (he x _).mpr
    simpa only [map_zero] using b.zero x
  · intro x u v hu hv
    apply (he x _).mpr
    simpa only [map_add] using b.add x _ _ ((he x _).mp hu) ((he x _).mp hv)
  · intro x u hu
    apply (he x _).mpr
    simpa only [map_neg] using b.neg x _ ((he x _).mp hu)
  · intro x a u ha hu
    apply (he x _).mpr
    simpa only [map_smul] using b.smul x a _ ha ((he x _).mp hu)

def Realizes.onOpen (h : Realizes PR PD PB e) (U : Opens S) :
    h.source.sectionModule h.ring U ≃ₗ[h.ring.sectionRing U]
      h.target.sectionModule h.ring U :=
  sectionsLinearEquiv h.ring h.source h.target e h.criterion U

def Realizes.sections (h : Realizes PR PD PB e) (U : Opens S) :
    Sections PD U ≃ Sections PB U :=
  sectionsEquiv (fun x => (e x).toEquiv) h.criterion U

theorem Realizes.natural (h : Realizes PR PD PB e) {U V : Opens S} (i : U ≤ V)
    (u : Sections PD V) :
    restrict i (h.sections V u) = h.sections U (restrict i u) := rfl

theorem Realizes.stalk (h : Realizes PR PD PB e) (x : S) (u : Stalk PD x) :
    h.targetGood.stalkEquiv x (mapStalk (fun y => (e y).toEquiv) h.criterion x u) =
      e x (h.sourceGood.stalkEquiv x u) :=
  mapStalk_value _ h.criterion x u

end Isomorphisms

abbrev integerReg : Reg (fun _ : S => ℤ) := scalarReg integerCoordinates

theorem integerReg_iff (s : S) (a : S → ℤ) :
    integerReg s a ↔ ∀ᶠ y in 𝓝 s, a y = a s := by
  constructor
  · rintro ⟨v,h⟩
    have he := eventually_eventually_nhds.mpr (Germ.coe_eq.mp h.self_of_nhds.symm)
    filter_upwards [h,he] with t ht ht'
    exact (integerCoordinates t).inj (ht.trans (Germ.coe_eq.mpr ht'))
  · intro h
    refine ⟨fun _ => a s,h.mono ?_⟩
    intro t ht
    rw [ht]
    rfl

theorem ring_Z : RingReg (integerReg (S := S)) where
  zero _ := ⟨fun _ => 0,Eventually.of_forall fun _ => rfl⟩
  one _ := ⟨fun _ => 1,Eventually.of_forall fun _ => rfl⟩
  add s _ _ ha hb := (integerReg_iff s _).mpr (((integerReg_iff _ _).mp ha).and
    ((integerReg_iff _ _).mp hb) |>.mono fun _ h => congrArg₂ (· + ·) h.1 h.2)
  neg s _ ha := (integerReg_iff s _).mpr (((integerReg_iff _ _).mp ha).mono
    fun _ h => congrArg Neg.neg h)
  mul s _ _ ha hb := (integerReg_iff s _).mpr (((integerReg_iff _ _).mp ha).and
    ((integerReg_iff _ _).mp hb) |>.mono fun _ h => congrArg₂ (· * ·) h.1 h.2)

theorem ring_O : RingReg (OReg (S := S) E) where
  zero := O_zero E
  one := O_one E
  add := by
    rintro s a b ⟨u,hu⟩ ⟨v,hv⟩
    refine ⟨u + v,?_⟩
    filter_upwards [hu,hv] with t h k
    exact congrArg₂ (· + ·) h k
  neg := by
    rintro s a ⟨u,hu⟩
    exact ⟨-u,hu.mono fun _ h => congrArg Neg.neg h⟩
  mul := by
    rintro s a b ⟨u,hu⟩ ⟨v,hv⟩
    refine ⟨u * v,?_⟩
    filter_upwards [hu,hv] with t h k
    exact congrArg₂ (· * ·) h k

variable (p : Products f)

theorem module_H : ModuleReg (OReg E) (HReg E p) where
  zero := H_zero E p
  add := H_add E p
  neg s a ha := by
    simpa only [neg_smul,one_smul] using H_smul E p s _ _ ((ring_O E).neg s _ (O_one E s)) ha
  smul := H_smul E p

theorem module_Z : ModuleReg integerReg (ZReg p) where
  zero := regular_zero p integerGerms_local integerCoordinates integral_ring ring_Z.zero
  add := regular_add p integerGerms_local integerCoordinates integral_ring ring_Z.one
  neg s a ha := by
    refine (good_Z p).congr ?_
      (regular_smul p integerGerms_local integerCoordinates integral_ring ring_Z.zero s _ _
        (ring_Z.neg s _ (ring_Z.one s)) ha)
    exact Eventually.of_forall fun t => neg_one_smul ℤ (a t)
  smul := regular_smul p integerGerms_local integerCoordinates integral_ring ring_Z.zero

theorem eta_iso : Realizes (OReg E) (sourceReg E p) (HReg E p) (scalarMap E p) :=
  realize (ring_O E) (module_H E p) (good_H E p) (scalarMap E p) (eta_regular E p)

theorem iota_iso (hg : Continuous g) :
    Realizes integerReg (inverse g (ZReg p)) (ZReg (p.change hg)) (latticeMap p hg) :=
  realize ring_Z (module_Z (p.change hg)) (good_Z (p.change hg)) (latticeMap p hg)
    (iota_regular p hg)

variable (hg : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ⊤ g)

theorem beta_iso :
    letI : ∀ t : T, Algebra (AnalyticStalk E (g t)) (AnalyticStalk F t) := stalkAlg E F hg
    Realizes (OReg F) (targetReg E F p hg) (HReg F (p.change hg.continuous))
      (analyticMap E F p hg) := by
  let _ : ∀ t : T, Algebra (AnalyticStalk E (g t)) (AnalyticStalk F t) := stalkAlg E F hg
  exact realize (ring_O F) (module_H F (p.change hg.continuous))
    (good_H F (p.change hg.continuous)) (analyticMap E F p hg) (beta_regular E F p hg)

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
end

noncomputable section
open Filter Topology TopologicalSpace Set
open scoped Manifold TensorProduct
open NonlinearHodge.PaperGeometry.Submersion
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

variable {S X T : Type} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace T]
  {f : X → S} {g : T → S}
  (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace F T]

open TensorProduct

open LocalSheaf
variable (p : Products f) (hg : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ⊤ g)

abbrev iteratedReg :=
  letI : ∀ t : T, Algebra (AnalyticStalk E (g t)) (AnalyticStalk F t) := stalkAlg E F hg
  tensor (fun t : T => AnalyticStalk E (g t)) (OReg F) (inverse g (sourceReg E p))

def pullEta (t : T) :=
  letI := stalkAlg E F hg t
  (scalarMap E p (g t)).baseChange (AnalyticStalk E (g t)) (AnalyticStalk F t) _ _

def cancel (t : T) :=
  letI := stalkAlg E F hg t
  (AlgebraTensorModule.cancelBaseChange ℤ (AnalyticStalk E (g t))
    (AnalyticStalk F t) (AnalyticStalk F t) (lattice p (g t))).trans
      ((latticeMap p hg.continuous t).baseChange ℤ (AnalyticStalk F t) _ _)

theorem pull_eta_iso :
    letI : ∀ t : T, Algebra (AnalyticStalk E (g t)) (AnalyticStalk F t) := stalkAlg E F hg
    Realizes (OReg F) (iteratedReg E F p hg) (targetReg E F p hg)
      (pullEta E F p hg) := by
  let _ : ∀ t : T, Algebra (AnalyticStalk E (g t)) (AnalyticStalk F t) := stalkAlg E F hg
  have H := beta_iso E F p hg
  apply realize (ring_O F) H.source H.sourceGood (pullEta E F p hg)
  apply tensor_iff (fun y : T => AnalyticStalk E (g y)) (good_O F)
    ((eta_iso E p).sourceGood.inverse hg.continuous) H.sourceGood
    (fun t => (pullEta E F p hg t).toAddEquiv.toIntLinearEquiv) _ H.source.zero H.source.add
  intro z a v ha hv
  obtain ⟨w,hw,ew⟩ := hv
  have hr : inverse g (HReg E p) z (fun y => scalarMap E p (g y) (v y)) :=
    ⟨_,(eta_regular E p _ _).mp hw,ew.mono fun y h => congrArg (scalarMap E p (g y)) h⟩
  apply (beta_regular E F p hg z _).mpr
  change HReg F (p.change hg.continuous) z
    (fun y => analyticMap E F p hg y
      (pullEta E F p hg y (a y ⊗ₜ[AnalyticStalk E (g y)] v y)))
  simp only [pullEta,LinearEquiv.baseChange_tmul,analyticMap_tmul]
  exact H_smul F (p.change hg.continuous) z a _ ha (analyticPull_regular E F p hg z _ hr)

theorem cancel_iso :
    letI : ∀ t : T, Algebra (AnalyticStalk E (g t)) (AnalyticStalk F t) := stalkAlg E F hg
    Realizes (OReg F) (iteratedReg E F p hg) (sourceReg F (p.change hg.continuous))
      (cancel E F p hg) := by
  let _ : ∀ t : T, Algebra (AnalyticStalk E (g t)) (AnalyticStalk F t) := stalkAlg E F hg
  have H := eta_iso F (p.change hg.continuous)
  apply realize (ring_O F) H.source H.sourceGood (cancel E F p hg)
  intro t u
  rw [(pull_eta_iso E F p hg).criterion, (beta_iso E F p hg).criterion, H.criterion]
  exact iff_of_eq (congrArg (HReg F (p.change hg.continuous) t)
    (funext fun y => stalk_square E F p hg y (u y)))

theorem open_square (V : Opens T) (u : Sections (iteratedReg E F p hg) V) :
    (beta_iso E F p hg).sections V ((pull_eta_iso E F p hg).sections V u) =
      (eta_iso F (p.change hg.continuous)).sections V ((cancel_iso E F p hg).sections V u) := by
  apply Subtype.ext
  funext y
  exact stalk_square E F p hg y.val (u.val y)

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
end

noncomputable section
open Filter Topology TopologicalSpace Set
open scoped Manifold

namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
open LocalSheaf

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

variable {S X T : Type} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace T]
  {f : X → S} {g : T → S}
  (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace F T]

/-- The inverse image of the integral coefficient sheaf consists exactly
    of functions constant in a neighborhood of the point. -/
theorem invCoeff_integer_iff (hf : Continuous f) (x : X) (u : X → ℤ) :
    u ∈ invCoeff f integerGerms integerCoordinates x ↔
      ∃ n : ℤ, ∀ᶠ y in 𝓝 x, u y = n := by
  constructor
  · rintro ⟨v,⟨n,hn⟩,hv⟩
    have he : ∀ᶠ s in 𝓝 (f x), n = v s := Germ.coe_eq.mp hn
    refine ⟨n,?_⟩
    filter_upwards [hv,hf.continuousAt.eventually he] with y hy he'
    exact hy.trans he'.symm
  · rintro ⟨n,hn⟩
    exact ⟨fun _ => n,⟨n,rfl⟩,hn⟩

/-- On an open set the integral coefficient condition is just continuity
    with values in the discrete group of integers. -/
theorem integerSections_iff (hf : Continuous f) (U : Opens X) (u : X → ℤ) :
    (∀ x ∈ U, u ∈ invCoeff f integerGerms integerCoordinates x) ↔
      ContinuousOn u U := by
  constructor
  · intro h x hx
    obtain ⟨n,hn⟩ := (invCoeff_integer_iff hf x u).mp (h x hx)
    exact ((continuousAt_const (y := n)).congr (EventuallyEq.symm hn)).continuousWithinAt
  · intro h x hx
    apply (invCoeff_integer_iff hf x u).mpr
    exact ⟨u x, (h.continuousAt (U.isOpen.mem_nhds hx)).eventually
      (isOpen_discrete {u x} |>.eventually_mem (Set.mem_singleton _))⟩

/-- A specified representative of a holomorphic germ is analytic on a
    neighborhood. Only its values near the base point matter. -/
theorem analyticGerms_iff (s : S) (u : S → ℂ) :
    analyticGerms E s (↑u) ↔ ∀ᶠ y in 𝓝 s, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ) ⊤ u y := by
  constructor
  · rintro ⟨v,he,hv⟩
    have h : v =ᶠ[𝓝 s] u := Germ.coe_eq.mp he
    filter_upwards [h.eventually_nhds,hv] with y hy h'
    exact h'.congr_of_eventuallyEq (show v =ᶠ[𝓝 y] u from hy).symm
  · intro h
    exact ⟨u,rfl,h⟩

theorem invCoeff_analytic_iff (hf : Continuous f) (x : X) (u : X → ℂ) :
    u ∈ invCoeff f (analyticGerms E) (analyticCoordinates E) x ↔
      ∃ (U : Opens S), f x ∈ U ∧ ∃ v : S → ℂ, ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ,ℂ) ⊤ v U ∧
        ∀ᶠ y in 𝓝 x, f y ∈ U ∧ u y = v (f y) := by
  constructor
  · rintro ⟨v,hv,he⟩
    obtain ⟨W,hw,ho,h⟩ := mem_nhds_iff.mp ((analyticGerms_iff E _ _).mp hv)
    exact ⟨⟨W,ho⟩,h,v,fun _ hy => (hw hy).contMDiffWithinAt,
      (hf.continuousAt.eventually (ho.eventually_mem h)).and he⟩
  · rintro ⟨U,hx,v,hv,he⟩
    refine ⟨v,(analyticGerms_iff E _ _).mpr ?_,he.mono (fun _ h => h.2)⟩
    exact (U.isOpen.eventually_mem hx).mono fun _ hy =>
      hv.contMDiffAt (U.isOpen.mem_nhds hy)

theorem scalarReg_analytic_iff (s : S) (u : ∀ t, AnalyticStalk E t) :
    scalarReg (analyticCoordinates E) s u ↔
      ∃ (U : Opens S), s ∈ U ∧ ∃ v : S → ℂ, ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ,ℂ) ⊤ v U ∧
        ∀ t ∈ U, (u t).val = ↑v := by
  constructor
  · rintro ⟨v,hv⟩
    have he : ∀ᶠ t in 𝓝 s, (u t).val = ↑v := hv
    have ha := (analyticGerms_iff E s v).mp (he.self_of_nhds ▸ (u s).property)
    obtain ⟨W,hw,ho,h⟩ := mem_nhds_iff.mp (ha.and he)
    exact ⟨⟨W,ho⟩,h,v,fun _ hy => (hw hy).1.contMDiffWithinAt,
      fun _ hy => (hw hy).2⟩
  · rintro ⟨U,hs,v,_,h⟩
    exact ⟨v,(U.isOpen.eventually_mem hs).mono h⟩

private def center (s : S) (w : Germ (𝓝 s) ℂ) : ℂ :=
  Germ.liftOn w (fun f => f s) (fun _ _ h => h.self_of_nhds)

private def extended (U : Opens S) (v : U → ℂ) (s : S) : ℂ := by
  classical
  exact if h : s ∈ U then v ⟨s,h⟩ else 0

private theorem extended_mem {U : Opens S} (v : U → ℂ) {s : S} (hs : s ∈ U) :
    extended U v s = v ⟨s,hs⟩ := by
  simp [extended,hs]

/-- Ordinary holomorphic functions on the open submanifold. -/
abbrev HolomorphicOnOpen (U : Opens S) :=
  {v : U → ℂ // ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,ℂ) ⊤ v}

private def values {U : Opens S} (a : Sections (scalarReg (analyticCoordinates E)) U) :
    U → ℂ := fun t => center t.val (a.val t).val

private theorem values_germ {U : Opens S} (a : Sections (scalarReg (analyticCoordinates E)) U)
    (t : U) : (a.val t).val = ↑(extended U (values E a)) := by
  obtain ⟨b,⟨v,hv⟩,he⟩ := a.property t
  change ∀ᶠ y in 𝓝 t.val, (b y).val = ↑v at hv
  refine (congrArg Subtype.val (he.self_of_nhds t.property)).trans
    (hv.self_of_nhds.trans (Germ.coe_eq.mpr ?_))
  filter_upwards [hv,he,U.isOpen.eventually_mem t.property] with s hs hs' hU
  rw [extended_mem _ hU]
  unfold values
  rw [hs' hU, hs]
  rfl

private def asFunction (U : Opens S)
    (a : Sections (scalarReg (analyticCoordinates E)) U) : HolomorphicOnOpen E U := by
  refine ⟨values E a,fun t => ?_⟩
  have h : analyticGerms E t.val (↑(extended U (values E a))) :=
    (values_germ E a t) ▸ (a.val t).property
  have hd := ((analyticGerms_iff E t.val _).mp h).self_of_nhds
  have h' := (contMDiffAt_subtype_iff (x := t)).mpr hd
  simpa only [extended_mem _ (Subtype.property _)] using h'

private theorem function_germ {U : Opens S} (v : HolomorphicOnOpen E U) (s : S) (hs : s ∈ U) :
    analyticGerms E s (↑(extended U v.val)) := by
  apply (analyticGerms_iff E s _).mpr
  filter_upwards [U.isOpen.eventually_mem hs] with y hy
  apply (contMDiffAt_subtype_iff (x := (⟨y,hy⟩ : U))).mp
  have h : (fun z : U => extended U v.val z.val) = v.val :=
    funext (fun z => extended_mem _ z.property)
  rw [h]
  exact v.property _

private def asSection (U : Opens S) (v : HolomorphicOnOpen E U) :
    Sections (scalarReg (analyticCoordinates E)) U := by
  classical
  refine ⟨fun t => ⟨_,function_germ E v _ t.property⟩,?_⟩
  intro s
  let w : ∀ t, AnalyticStalk E t := fun t =>
    if h : t ∈ U then ⟨_,function_germ E v t h⟩ else 0
  have hw : ∀ t (ht : t ∈ U), w t = ⟨_,function_germ E v t ht⟩ := by
    intro t ht
    unfold w
    rw [dite_eq_left ht]
  refine ⟨w,⟨extended U v.val,?_⟩,?_⟩
  · filter_upwards [U.isOpen.eventually_mem s.property] with t ht
    exact congrArg Subtype.val (hw t ht)
  · exact Eventually.of_forall fun t ht => (hw t ht).symm

/-- The scalar presentation on each open is precisely the sheaf of
    holomorphic functions. The inverse assigns the germ at every point. -/
def scalarSectionsEquiv (U : Opens S) :
    Sections (scalarReg (analyticCoordinates E)) U ≃ HolomorphicOnOpen E U where
  toFun := asFunction E U
  invFun := asSection E U
  left_inv a := by
    apply Subtype.ext
    funext t
    exact Subtype.ext (values_germ E a t).symm
  right_inv v := by
    apply Subtype.ext
    funext t
    exact extended_mem v.val t.property

theorem scalarSectionsEquiv_germ (U : Opens S)
    (a : Sections (scalarReg (analyticCoordinates E)) U) (s : U) :
    (a.val s).val = ↑(extended U (scalarSectionsEquiv E U a).val) :=
  values_germ E a s

theorem scalarSectionsEquiv_restrict {U V : Opens S} (i : V ≤ U)
    (a : Sections (scalarReg (analyticCoordinates E)) U) (s : V) :
    (scalarSectionsEquiv E V (restrict i a)).val s =
      (scalarSectionsEquiv E U a).val ⟨s.val,i s.property⟩ := rfl

variable (g : T → S) (hg : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ⊤ g)

theorem pullStalk_repr (t : T) (a : AnalyticStalk E (g t))
    (v : S → ℂ) (hv : a.val = ↑v) :
    (pullStalk E F g hg t a).val = ↑(v ∘ g) := by
  change a.val.compTendsto g (hg t).continuousAt = _
  rw [hv]
  rfl

theorem scalarReg_pull (t : T) (a : ∀ s, AnalyticStalk E s)
    (ha : scalarReg (analyticCoordinates E) (g t) a) :
    scalarReg (analyticCoordinates F) t (fun z => pullStalk E F g hg z (a (g z))) := by
  obtain ⟨v,hv⟩ := ha
  refine ⟨v ∘ g,?_⟩
  filter_upwards [(hg t).continuousAt.eventually hv] with z hz
  exact pullStalk_repr E F g hg z _ v hz

def pullScalarSections (U : Opens S) (a : Sections (scalarReg (analyticCoordinates E)) U) :
    Sections (scalarReg (analyticCoordinates F)) (along g hg.continuous U) := by
  refine ⟨fun z => pullStalk E F g hg z.val (a.val ⟨g z.val,z.property⟩),?_⟩
  intro z
  obtain ⟨v,hv,he⟩ := a.property ⟨g z.val,z.property⟩
  refine ⟨_,scalarReg_pull E F g hg z.val v hv,?_⟩
  filter_upwards [(hg z.val).continuousAt.eventually he] with w hw
  intro hw'
  exact congrArg (pullStalk E F g hg w) (hw hw')

/-- The map on holomorphic sections induced by the stalk ring maps
    coincides, pointwise on every open, with composition. -/
theorem pullScalarSections_apply (U : Opens S)
    (a : Sections (scalarReg (analyticCoordinates E)) U) (t : along g hg.continuous U) :
    (scalarSectionsEquiv F _ (pullScalarSections E F g hg U a)).val t =
      (scalarSectionsEquiv E U a).val ⟨g t.val,t.property⟩ := by
  let s : U := ⟨g t.val,t.property⟩
  let v := (scalarSectionsEquiv E U a).val
  have he := pullStalk_repr E F g hg t.val (a.val s) (extended U v)
    (scalarSectionsEquiv_germ E U a s)
  change center t.val (pullStalk E F g hg t.val (a.val s)).val = v s
  rw [he]
  exact extended_mem v s.property

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
end

noncomputable section
open Filter Topology TopologicalSpace Set
open scoped Manifold TensorProduct
open NonlinearHodge.PaperGeometry.Submersion
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

variable {S X T : Type} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace T]
  {f : X → S} {g : T → S}
  (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace F T]

open TensorProduct

open LocalSheaf

/-- Equality on every open set, including sections that are tensor sums
only locally. The horizontal map upstairs is the scalar extension of η. -/
def CommutingOnOpens (p : Products f) (hg : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ⊤ g) : Prop :=
  ∀ (V : Opens T) (u : Sections (iteratedReg E F p hg) V),
    (beta_iso E F p hg).sections V ((pull_eta_iso E F p hg).sections V u) =
      (eta_iso F (p.change hg.continuous)).sections V ((cancel_iso E F p hg).sections V u)

theorem commutes_on_opens (p : Products f) (hg : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ⊤ g) :
    CommutingOnOpens E F p hg := open_square E F p hg

/-- The first coefficient isomorphism, separately over the original
base, without requiring a test map. The two coefficient descriptions
identify the sheaves used in the function resolution. -/
theorem scalar_extension (family : SmoothProjectiveCurves f) :
    let p := productsOfCurve family
    (∀ x (u : X → ℤ), u ∈ invCoeff f integerGerms integerCoordinates x ↔
      ∃ n : ℤ, ∀ᶠ y in 𝓝 x, u y = n) ∧
    (∀ x (u : X → ℂ), u ∈ invCoeff f (analyticGerms E) (analyticCoordinates E) x ↔
      ∃ U : Opens S, f x ∈ U ∧ ∃ v : S → ℂ, ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ,ℂ) ⊤ v U ∧
        ∀ᶠ y in 𝓝 x, f y ∈ U ∧ u y = v (f y)) ∧
    Realizes (OReg E) (sourceReg E p) (HReg E p) (scalarMap E p) ∧
    (∀ s a x, scalarMap E p s (a ⊗ₜ[ℤ] x) = a • coefficient E p s x) :=
  ⟨invCoeff_integer_iff family.continuous,invCoeff_analytic_iff E family.continuous,
    eta_iso E _,scalarMap_tmul E _⟩

/-- Integral scalar extension and base change on arbitrary opens.
The inverse images, extension of scalars and vertical isomorphisms
are sheaves of locally represented sections. The lower projection is
the actual pullback of f. The three formulas identify the linear
equivalences with the coefficient inclusion and pullback of classes
in the unrestricted-function resolution, independently of charts. -/
theorem integralScalarExtensionForCurves (family : SmoothProjectiveCurves f)
    (g : T → S) (hg : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ⊤ g) :
    let p := productsOfCurve family
    let q := p.change hg.continuous
    letI : ∀ t : T, Algebra (AnalyticStalk E (g t)) (AnalyticStalk F t) := stalkAlg E F hg
    Realizes (OReg E) (sourceReg E p) (HReg E p) (scalarMap E p) ∧
    Realizes (OReg F) (sourceReg F q) (HReg F q) (scalarMap F q) ∧
    Realizes integerReg (inverse g (ZReg p)) (ZReg q) (latticeMap p hg.continuous) ∧
    Realizes (OReg F) (targetReg E F p hg) (HReg F q) (analyticMap E F p hg) ∧
    Realizes (OReg F) (iteratedReg E F p hg) (targetReg E F p hg) (pullEta E F p hg) ∧
    Realizes (OReg F) (iteratedReg E F p hg) (sourceReg F q) (cancel E F p hg) ∧
    (∀ s a x, scalarMap E p s (a ⊗ₜ[ℤ] x) = a • coefficient E p s x) ∧
    (∀ t a x, scalarMap F q t (a ⊗ₜ[ℤ] x) = a • coefficient F q t x) ∧
    (∀ t x, latticeMap p hg.continuous t x = integralPull p hg.continuous t x) ∧
    (∀ t a x, analyticMap E F p hg t (a ⊗ₜ[AnalyticStalk E (g t)] x) =
        a • analyticPull E F p hg t x) ∧
    CommutingOnOpens E F p hg := by
  let p := productsOfCurve family
  let _ : ∀ t : T, Algebra (AnalyticStalk E (g t)) (AnalyticStalk F t) := stalkAlg E F hg
  exact ⟨(scalar_extension E family).2.2.1, eta_iso F (p.change hg.continuous),
    iota_iso p hg.continuous, beta_iso E F p hg,
    pull_eta_iso E F p hg, cancel_iso E F p hg, scalarMap_tmul E p,
    scalarMap_tmul F (p.change hg.continuous), latticeMap_apply p hg.continuous,
    analyticMap_tmul E F p hg, commutes_on_opens E F p hg⟩

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
end
