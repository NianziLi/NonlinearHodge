import ComplexFiberBundle.Geometry.PeriodMaps.FirstImageCoordinates
import ComplexFiberBundle.Geometry.PeriodMaps.SquarePull
import ComplexFiberBundle.Geometry.PeriodMaps.StalkArithmetic
import ComplexFiberBundle.Geometry.PeriodMaps.LocalTensorSheaves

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
variable (p : Products f)
  {A : Type} [CommRing A] {P : ∀ t : S, Germ (𝓝 t) A → Prop}
  {M : S → Type} [∀ t, CommRing (M t)]
  (hp : ∀ s, BaseGermsLocal s P) (G : ∀ t, GermCoordinates t P (M t))

/-- Sections are assignments of germs locally given by a single
section in the function resolution on the inverse image. -/
def imageReg : Reg (ROne p hp G) := fun s x =>
  ∃ (U : Opens S) (_ : s ∈ U) (a : HOne (invCoeff f P G) (preOpen p.cont U)),
    ∀ t (ht : t ∈ U), x t = openGerm p.cont _ U a ht

theorem good_image : Good (imageReg p hp G) where
  congr := by
    rintro s x y e ⟨U,hs,a,hx⟩
    obtain ⟨W,hw,ho,h⟩ := mem_nhds_iff.mp (e.and (U.isOpen.eventually_mem hs))
    let V : Opens S := ⟨W,ho⟩
    have i : V ≤ U := fun _ ht => (hw ht).2
    refine ⟨V,h,resH (pre_le p.cont i) a,fun t ht => ?_⟩
    exact (hw ht).1.symm.trans ((hx t (i ht)).trans (Quot.sound ⟨i,rfl⟩))
  nearby := by
    rintro s x ⟨U,hs,a,hx⟩
    exact (U.isOpen.eventually_mem hs).mono fun _ ht => ⟨U,ht,a,hx⟩
  full := by
    classical
    intro s e
    change ContinuousGerm p.cont (invCoeff f P G) s at e
    refine Quot.inductionOn e ?_
    rintro ⟨U,hs,a⟩
    let x : ∀ t, ROne p hp G t :=
      fun t => if ht : t ∈ U then openGerm p.cont _ U a ht else 0
    have hx : ∀ t (ht : t ∈ U), x t = openGerm p.cont _ U a ht :=
      fun t ht => dite_eq_left ht
    exact ⟨x,⟨U,hs,a,hx⟩,hx s hs⟩
  separated := by
    rintro s x y ⟨U,hs,a,hx⟩ ⟨V,hv,b,hy⟩ h
    obtain ⟨W,hw,i,j,e⟩ := (openGerms_equal p.cont a b hs hv).mp
      ((hx s hs).symm.trans (h.trans (hy s hv)))
    filter_upwards [W.isOpen.eventually_mem hw] with t ht
    exact (hx t (i ht)).trans (((openGerms_equal p.cont a b (i ht) (j ht)).mpr
      ⟨W,ht,i,j,e⟩).trans (hy t (j ht)).symm)

def imageSections (V : Opens S) :
    Sections (imageReg p hp G) V ≃ continuousSections p.cont (invCoeff f P G) V where
  toFun x := by
    refine ⟨x.val,?_⟩
    intro s
    obtain ⟨v,⟨U,hs,a,hv⟩,e⟩ := x.property s
    obtain ⟨W,hw,ho,h⟩ := mem_nhds_iff.mp (e.and (U.isOpen.eventually_mem hs))
    let D : Opens S := ⟨W,ho⟩
    have i : D ≤ U := fun _ ht => (hw ht).2
    refine ⟨D,h,resH (pre_le p.cont i) a,fun t ht => ?_⟩
    exact ((hw ht).1 t.property).trans ((hv t.val (i ht)).trans (Quot.sound ⟨i,rfl⟩))
  invFun y := by
    classical
    refine ⟨y.val,?_⟩
    intro s
    obtain ⟨U,hs,a,hy⟩ := y.property s
    let x : ∀ t, ROne p hp G t :=
      fun t => if ht : t ∈ U then openGerm p.cont _ U a ht else 0
    have hx : ∀ t (ht : t ∈ U), x t = openGerm p.cont _ U a ht :=
      fun t ht => dite_eq_left ht
    refine ⟨x,⟨U,hs,a,hx⟩,?_⟩
    filter_upwards [U.isOpen.eventually_mem hs] with t ht
    exact fun h => (hy ⟨t,h⟩ ht).trans (hx t ht).symm
  left_inv _ := rfl
  right_inv _ := rfl

theorem imageSections_restrict {U V : Opens S} (i : U ≤ V)
    (x : Sections (imageReg p hp G) V) :
    imageSections p hp G U (restrict i x) =
      continuousRes p.cont i (imageSections p hp G V x) := rfl

/-- A section of the coefficient sheaf is locally a single function
with the specified germs. -/
def scalarReg : Reg M := fun s a =>
  ∃ u : S → A, ∀ᶠ t in 𝓝 s, (G t).write (a t) = u

include hp in
theorem good_scalar : Good (scalarReg G) where
  congr := by
    rintro s a b e ⟨u,h⟩
    refine ⟨u,?_⟩
    filter_upwards [e,h] with t et ht
    rwa [← et]
  nearby := by
    rintro s a ⟨u,h⟩
    exact (eventually_eventually_nhds.mpr h).mono fun t ht => ⟨u,ht⟩
  full := by
    classical
    intro s m
    obtain ⟨u,hu⟩ := (G s).representative m
    have h : P s u := hu.symm ▸ (G s).allowed m
    let a : ∀ t, M t :=
      fun t => if ht : P t u then ((G t).onto _ ht).choose else 0
    have ha (t : S) (ht : P t u) : (G t).write (a t) = u := by
      simp only [a,dite_eq_left ht]
      exact ((G t).onto _ ht).choose_spec
    exact ⟨a,⟨u,(hp s u h).mono ha⟩,(G s).inj ((ha s h).trans hu)⟩
  separated := by
    rintro s a b ⟨u,hu⟩ ⟨v,hv⟩ e
    have h := Germ.coe_eq.mp (hu.self_of_nhds.symm.trans
      ((congrArg (G s).write e).trans hv.self_of_nhds))
    filter_upwards [hu,hv,eventually_eventually_nhds.mpr h] with t ha hb ht
    exact (G t).inj (ha.trans ((Germ.coe_eq.mpr ht).trans hb.symm))

theorem mixed_actual (hm : RingCoordinates G) (s : S)
    (m n : M s) (x y z : ROne p hp G s) :
    Mixed p.cont G m n x y z ↔ z = m • x + n • y := by
  erw [mixed_iff p.cont (p.chart s) G hm (hp s)]
  change (linearCoords p hp G s) z =
      m • (linearCoords p hp G s) x + n • (linearCoords p hp G s) y ↔ _
  rw [← map_smul,← map_smul,← map_add,(linearCoords p hp G s).injective.eq_iff]

/-- With a common domain, ordinary pointwise combinations of
resolution representatives give the stalk operations. -/
theorem image_mix (hm : RingCoordinates G) (s : S)
    {m n : ∀ t, M t} {x y : ∀ t, ROne p hp G t}
    (ha : scalarReg G s m) (hd : scalarReg G s n)
    (hx : imageReg p hp G s x) (hy : imageReg p hp G s y) :
    imageReg p hp G s (fun t => m t • x t + n t • y t) := by
  classical
  obtain ⟨U,hs,a,d,ha',hd',v,w,r,ea,ed,ex,ey,_,er⟩ :=
    (mixed_actual p hp G hm s (m s) (n s) (x s) (y s) _).mpr rfl
  obtain ⟨a₀,ha₀⟩ := ha
  obtain ⟨d₀,hd₀⟩ := hd
  have ea' := eventually_eventually_nhds.mpr
    (Germ.coe_eq.mp (ha₀.self_of_nhds.symm.trans ea))
  have ed' := eventually_eventually_nhds.mpr
    (Germ.coe_eq.mp (hd₀.self_of_nhds.symm.trans ed))
  let ext : Code (invCoeff f P G) (preOpen p.cont U) → ∀ t : S, ROne p hp G t := fun q t =>
    if ht : t ∈ U then (openGerm p.cont _ U (clQ q) ht : ROne p hp G t) else 0
  have he (q : Code (invCoeff f P G) (preOpen p.cont U)) (t : S) (ht : t ∈ U) :
      ext q t = openGerm p.cont _ U (clQ q) ht := dite_eq_left ht
  have reg (q) : imageReg p hp G s (ext q) := ⟨U,hs,clQ q,he q⟩
  have ev := (good_image p hp G).separated hx (reg v) (ex.trans (he v s hs).symm)
  have ew := (good_image p hp G).separated hy (reg w) (ey.trans (he w s hs).symm)
  refine (good_image p hp G).congr ?_ (reg r)
  filter_upwards [ev,ew,ha₀,hd₀,ea',ed',U.isOpen.eventually_mem hs]
    with t et et' h₁ h₂ h₃ h₄ ht
  exact (mixed_actual p hp G hm t _ _ _ _ _).mp
    ⟨U,ht,a,d,ha',hd',v,w,r,h₁.trans (Germ.coe_eq.mpr h₃),h₂.trans (Germ.coe_eq.mpr h₄),
      et.trans (he v t ht),et'.trans (he w t ht),he r t ht,er⟩

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
end
