import NonlinearBKNMorphism.Geometry.FlatBundles.OriginalMonodromyMorphisms

/-! # A differential morphism commutes with monodromy -/

noncomputable section
set_option quotPrecheck false

open CategoryTheory Set Filter Topology
open scoped Manifold Topology

namespace NonlinearHodge.PaperGeometry.FlatCharts.HorizontalProducts

universe u
variable {X X' B Y Y' : ComplexManifold.{u}} {f : X.carrier → B.carrier}
  {g : X'.carrier → B.carrier} {ι κ : Type u}
  {s : ∀ x, TangentSequence.HorizontalLift (E := X.model) (B := B.model) f x}
  {s' : ∀ x, TangentSequence.HorizontalLift (E := X'.model) (B := B.model) g x}
  (A : HorizontalProducts X B Y f s ι) (D : HorizontalProducts X' B Y' g s' κ)
  (F : X ⟶ X') (over : ∀ x, g (F.toFun x) = f x)

local notation "IX" => 𝓘(ℂ,X.model)
local notation "IX'" => 𝓘(ℂ,X'.model)
local notation "IY" => 𝓘(ℂ,Y.model)
local notation "IY'" => 𝓘(ℂ,Y'.model)
local notation "IP" => ModelWithCorners.prod 𝓘(ℂ,B.model) IY

private def coreMap (z : A.core.TotalSpace) : D.core.TotalSpace :=
  D.originalEquiv.symm (F.toFun (A.originalEquiv z))

include over in
private theorem coreMap_over (z : A.core.TotalSpace) :
    (coreMap A D F z).1 = z.1 := (over _).trans (A.originalEquiv_proj z)

private def coreFiber (b : B.carrier) (y : Y.carrier) : Y'.carrier :=
  (coreMap A D F ⟨b,y⟩).2

include over in
private theorem coreFiber_holomorphic (b : B.carrier) :
    MDifferentiable IY IY' (coreFiber A D F b) := by
  let i := A.indexAt b
  let j := D.indexAt b
  let P := A.chart i
  intro y
  let z := P.toOpenPartialHomeomorph.symm (b,y)
  have hz : g (F.toFun z) ∈ (D.chart j).baseSet := by
    rw [over,P.proj_symm_apply' (A.covers b)]
    exact D.covers b
  have h : (fun w => coreFiber A D F b w) =
      (fun x => (D.chart j x).2) ∘ F.toFun ∘ fun w => P.toOpenPartialHomeomorph.symm (b,w) := by
    funext w
    have eq : g (F.toFun (P.toOpenPartialHomeomorph.symm (b,w))) = b :=
      (over _).trans (P.proj_symm_apply' (A.covers b))
    change (D.chart (D.indexAt (g (F.toFun (P.toOpenPartialHomeomorph.symm (b,w))))) _).2 = _
    rw [eq]
    rfl
  change MDifferentiableAt IY IY' (fun w => coreFiber A D F b w) y
  rw [h]
  have dh : MDifferentiableAt IY IP (fun w : Y.carrier => (b,w)) y :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  exact (D.label_diff j hz).comp y ((F.holomorphic z).comp y
    ((A.inverse i (b,y) (P.mem_target.mpr (A.covers b))).comp y dh))

include over in
private theorem coreFiber_in_charts (i : ι) (j : κ) (b : B.carrier)
    (hi : b ∈ (A.chart i).baseSet) (hj : b ∈ (D.chart j).baseSet) (y : Y.carrier) :
    (D.atlasBundle).label j b (coreFiber A D F b y) = A.fiberLabel D F i j ((A.atlasBundle).label i b y) b := by
  let z : A.core.TotalSpace := ⟨b,y⟩
  let w := coreMap A D F z
  have proj : w.1 = b := coreMap_over A D F over z
  have tgt := D.originalEquiv_in_chart w j (proj.symm ▸ hj)
  rw [show D.originalEquiv w = F.toFun (A.originalEquiv z) from D.originalEquiv.apply_symm_apply _] at tgt
  have ht : (D.core.localTriv j w).2 = (D.atlasBundle).label j b (coreFiber A D F b y) := by
    change D.core.coordChange (D.indexAt w.1) j w.1 w.2 = _
    rw [proj]
    rfl
  have src := A.originalEquiv_in_chart z i hi
  have src' : A.chart i (A.originalEquiv z) = (b,(A.atlasBundle).label i b y) := by
    rw [src]
    rfl
  have hz : A.originalEquiv z ∈ (A.chart i).source := (A.chart i).mem_source.mpr (by
    rw [A.originalEquiv_proj z]
    exact hi)
  have left := (A.chart i).toOpenPartialHomeomorph.left_inv hz
  change (A.chart i).toOpenPartialHomeomorph.symm (A.chart i (A.originalEquiv z)) = A.originalEquiv z at left
  rw [src'] at left
  change _ = (D.chart j (F.toFun ((A.chart i).toOpenPartialHomeomorph.symm (b,(A.atlasBundle).label i b y)))).2
  rw [left]
  exact ht.symm.trans (congrArg Prod.snd tgt).symm

variable (preserve : ∀ x v, mfderiv 𝓘(ℂ,X.model) 𝓘(ℂ,X'.model) F.toFun x ((s x).val v) =
  (s' (F.toFun x)).val v)

include preserve over in
private theorem coreFiber_continuation {b c : B.carrier} (γ : Path b c) (y : Y.carrier) :
    coreFiber A D F c ((A.atlasBundle).endpoint γ y) = (D.atlasBundle).endpoint γ (coreFiber A D F b y) := by
  let patch (i : ι × κ) := (A.chart i.1).baseSet ∩ (D.chart i.2).baseSet
  have loc := (preserves_horizontal_iff_fiberLabel_locallyConstant A D F over).mp preserve
  let a := fun u => continuedValue Y A.core A.flat γ u y
  let d := fun u => continuedValue Y' D.core D.flat γ u (coreFiber A D F b y)
  obtain ⟨v,hv0,mono,⟨N,hN⟩,each⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (fun i : ι × κ => (((A.chart i.1).open_baseSet.inter (D.chart i.2).open_baseSet).preimage γ.continuous :
      IsOpen (γ ⁻¹' patch i)))
    (fun t _ => mem_iUnion.mpr ⟨⟨A.indexAt (γ t),D.indexAt (γ t)⟩,A.covers _,D.covers _⟩)
  have step (n : ℕ) : coreFiber A D F (γ (v n)) (a (v n)) = d (v n) := by
    induction n with
    | zero =>
      rw [hv0,γ.source]
      change coreFiber A D F b (continuedValue Y A.core A.flat γ 0 y) =
        continuedValue Y' D.core D.flat γ 0 (coreFiber A D F b y)
      rw [continuedValue_zero,continuedValue_zero]
    | succ n ih =>
      obtain ⟨⟨i,j⟩,inside⟩ := each n
      let t := v n
      let u := v (n+1)
      have htu : t ≤ u := mono n.le_succ
      have ht : γ t ∈ patch (i,j) := inside ⟨le_rfl,htu⟩
      have hu : γ u ∈ patch (i,j) := inside ⟨htu,le_rfl⟩
      have onA : Icc t u ⊆ γ ⁻¹' (A.chart i).baseSet := fun _ hz => (inside hz).1
      have onD : Icc t u ⊆ γ ⁻¹' (D.chart j).baseSet := fun _ hz => (inside hz).2
      have ae : (A.atlasBundle).label i (γ t) (a t) = (A.atlasBundle).label i (γ u) (a u) :=
        continued_chart_constant Y A.core A.flat γ i htu onA y
      have de : (D.atlasBundle).label j (γ t) (d t) = (D.atlasBundle).label j (γ u) (d u) :=
        continued_chart_constant Y' D.core D.flat γ j htu onD (coreFiber A D F b y)
      let w := (A.atlasBundle).label i (γ t) (a t)
      let m : Icc t u → patch (i,j) := fun z => ⟨γ z.val,inside z.property⟩
      have hm : Continuous m := (γ.continuous.comp continuous_subtype_val).subtype_mk _
      have pre : _root_.IsPreconnected (Icc t u) := by
        apply IsInducing.subtypeVal.isPreconnected_image.mp
        rw [Set.image_subtype_val_Icc]
        exact isPreconnected_Icc
      letI : PreconnectedSpace (Icc t u) := isPreconnected_iff_preconnectedSpace.mp pre
      have labels : A.fiberLabel D F i j w (γ t) = A.fiberLabel D F i j w (γ u) :=
        ((loc i j w).comp_continuous hm).apply_eq_of_isPreconnected isPreconnected_univ
          (mem_univ (⟨t,le_rfl,htu⟩ : Icc t u)) (mem_univ (⟨u,htu,le_rfl⟩ : Icc t u))
      have eq : (D.atlasBundle).label j (γ u) (coreFiber A D F (γ u) (a u)) = (D.atlasBundle).label j (γ u) (d u) := by
        rw [coreFiber_in_charts A D F over i j (γ u) hu.1 hu.2, ← ae, ← labels,
          ← coreFiber_in_charts A D F over i j (γ t) ht.1 ht.2,ih,de]
      change coreFiber A D F (γ u) (a u) = d u
      let k := D.indexAt (γ u)
      let e := D.core.coordChange j k (γ u)
      have inv (z : Y'.carrier) : e ((D.atlasBundle).label j (γ u) z) = z := by
        change D.core.coordChange j k (γ u) (D.core.coordChange k j (γ u) z) = z
        rw [D.core.coordChange_comp k j k _ ⟨⟨D.covers _,hu.2⟩,D.covers _⟩,
          D.core.coordChange_self k _ (D.covers _)]
      exact (inv _).symm.trans ((congrArg e eq).trans (inv _))
  have end_eq := step N
  rw [hN N le_rfl,γ.target] at end_eq
  exact end_eq

/-- A jointly holomorphic map preserving the tangent splittings gives an
atlas morphism on the same points and hence a natural map of monodromy. -/
def atlasMorphismOfDerivative : A.atlasBundle.Hom D.atlasBundle where
  toFun := coreMap A D F
  projects := coreMap_over A D F over
  holomorphic := coreFiber_holomorphic A D F over
  horizontal := coreFiber_continuation A D F over preserve

omit F over preserve

/-- Holomorphic maps over the base preserving the actual tangent splittings. -/
abbrev DifferentialMorphism :=
  {m : X ⟶ X' // (∀ x, g (m.toFun x) = f x) ∧
    (∀ x v, mfderiv IX IX' m.toFun x ((s x).val v) = (s' (m.toFun x)).val v)}

variable [LocallyPathConnectedSpace B.carrier]

/-- The two constructions are inverse on morphisms of the original bundles. -/
def differentialMorphismEquiv :
    DifferentialMorphism (X := X) (X' := X') (B := B) (s := s) (s' := s') ≃
      (A.atlasBundle ⟶ D.atlasBundle) where
  toFun m := atlasMorphismOfDerivative A D m.val m.property.1 m.property.2
  invFun m := ⟨holomorphicOriginalMap A D m,originalMap_over A D m,originalMap_horizontal A D m⟩
  left_inv m := by
    apply Subtype.ext
    apply ComplexManifold.HolomorphicMap.ext
    intro x
    change D.originalEquiv (D.originalEquiv.symm (m.val.toFun (A.originalEquiv
      (A.originalEquiv.symm x)))) = m.val.toFun x
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  right_inv m := by
    apply AtlasBundle.Hom.ext
    intro z
    change D.originalEquiv.symm (D.originalEquiv (m.toFun (A.originalEquiv.symm
      (A.originalEquiv z)))) = m.toFun z
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]

/-- Monodromy is fully faithful for maps of the original manifolds and their
actual tangent splittings. -/
def differentialMonodromyHomEquiv :
    DifferentialMorphism (X := X) (X' := X') (B := B) (s := s) (s' := s') ≃
      (A.atlasBundle.transport ⟶ D.atlasBundle.transport) :=
  (differentialMorphismEquiv A D).trans
    (AtlasBundle.fullyFaithfulMonodromy (B := B.carrier)).homEquiv

end NonlinearHodge.PaperGeometry.FlatCharts.HorizontalProducts
