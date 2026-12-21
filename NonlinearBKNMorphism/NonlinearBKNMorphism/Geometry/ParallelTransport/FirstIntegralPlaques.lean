import NonlinearBKNMorphism.Geometry.ParallelTransport.SmoothCompleteProducts
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.HolomorphicManifoldRegularity

/-! # From first integrals to adapted Frobenius charts -/

noncomputable section
open Set Filter Topology
open scoped Manifold Topology ContDiff

namespace NonlinearHodge.PaperGeometry.FlatCharts

universe u

private theorem bijective_pair {E B V : Type*}
    [AddCommGroup E] [Module ℂ E] [AddCommGroup B] [Module ℂ B] [AddCommGroup V] [Module ℂ V]
    (d : E →ₗ[ℂ] B) (l : E →ₗ[ℂ] V) (s : B →ₗ[ℂ] E)
    (right : ∀ v, d (s v) = v) (ker : LinearMap.ker l = LinearMap.range s)
    (surj : Function.Surjective l) : Function.Bijective (fun u => (d u,l u)) := by
  constructor
  · intro x y h
    have hl : x - y ∈ LinearMap.ker l := by
      rw [LinearMap.mem_ker, map_sub, show l x = l y from congrArg Prod.snd h,sub_self]
    obtain ⟨v,hv⟩ := LinearMap.mem_range.mp (ker ▸ hl)
    have hd : d (x - y) = 0 := by rw [map_sub,show d x = d y from congrArg Prod.fst h,sub_self]
    have hz : v = 0 := (right v).symm.trans ((congrArg d hv).trans hd)
    exact sub_eq_zero.mp (by simpa [hz] using hv.symm)
  · rintro ⟨b,z⟩
    obtain ⟨x,hx⟩ := surj z
    have hs : l (s (b - d x)) = 0 :=
      LinearMap.mem_ker.mp (ker.symm ▸ LinearMap.mem_range_self s (b - d x))
    refine ⟨x + s (b - d x),Prod.ext ?_ ?_⟩
    · change d (x + s (b - d x)) = b
      rw [map_add, right]
      abel
    · change l (x + s (b - d x)) = z
      rw [map_add,hx,hs,add_zero]

variable {X B Z : ComplexManifold.{u}} {f : X.carrier → B.carrier}
  (split : ∀ x, TangentSequence.HorizontalLift (E := X.model) (B := B.model) f x)

local notation "IX" => 𝓘(ℂ,X.model)
local notation "IB" => 𝓘(ℂ,B.model)
local notation "IZ" => 𝓘(ℂ,Z.model)
local notation "IP" => ModelWithCorners.prod 𝓘(ℂ,B.model) 𝓘(ℂ,Z.model)

/-- A submersive holomorphic first integral of the horizontal
distribution near x. This is the local output of holomorphic Frobenius. -/
structure FirstIntegral (Z : ComplexManifold.{u}) (x : X.carrier) where
  domain : Set X.carrier
  open_domain : IsOpen domain
  center : x ∈ domain
  label : X.carrier → Z.carrier
  holomorphic : ∀ y ∈ domain, MDifferentiableAt IX 𝓘(ℂ,Z.model) label y
  kernel : ∀ y ∈ domain, LinearMap.ker (mfderiv IX 𝓘(ℂ,Z.model) label y).toLinearMap =
    LinearMap.range (split y).val
  onto : Function.Surjective (mfderiv IX 𝓘(ℂ,Z.model) label x)

private theorem local_pair_IFT {m : X.carrier → B.carrier × Z.carrier} {U : Set X.carrier} {x : X.carrier}
    (oU : IsOpen U) (hx : x ∈ U)
    (dm : ∀ y ∈ U, MDifferentiableAt IX IP m y)
    (bij : Function.Bijective (mfderiv IX IP m x)) :
    ∃ e : OpenPartialHomeomorph X.carrier (B.carrier × Z.carrier),
      x ∈ e.source ∧ e.source ⊆ U ∧ Set.EqOn e m e.source ∧
        e.MDifferentiable IX IP := by
  let a := chartAt X.model x
  let b : OpenPartialHomeomorph (B.carrier × Z.carrier) (B.model × Z.model) :=
    chartAt (ModelProd B.model Z.model) (m x)
  let S := a.target ∩ a.symm ⁻¹' (U ∩ m ⁻¹' b.source)
  have mOn : ContinuousOn m U := fun y hy => (dm y hy).continuousAt.continuousWithinAt
  have oV : IsOpen (U ∩ m ⁻¹' b.source) := mOn.isOpen_inter_preimage oU b.open_source
  have oS : IsOpen S := a.symm.isOpen_inter_preimage oV
  have ax : x ∈ a.source := mem_chart_source _ _
  have bx : m x ∈ b.source := mem_chart_source (ModelProd B.model Z.model) (m x)
  have ha : a x ∈ S := ⟨a.map_source ax,by rw [mem_preimage,a.left_inv ax]; exact ⟨hx,bx⟩⟩
  let g : X.model → B.model × Z.model := fun y => b (m (a.symm y))
  have bD : b.MDifferentiable IP 𝓘(ℂ,B.model × Z.model) := by
    let b₁ := chartAt B.model (m x).1
    let b₂ := chartAt Z.model (m x).2
    have h₁ : b₁.MDifferentiable IB 𝓘(ℂ,B.model) := mdifferentiable_chart _
    have h₂ : b₂.MDifferentiable IZ 𝓘(ℂ,Z.model) := mdifferentiable_chart _
    refine ⟨?_,?_⟩
    · intro y hy
      have hfst : MDifferentiableAt IP IB Prod.fst y := mdifferentiableAt_fst
      have hsnd : MDifferentiableAt IP IZ Prod.snd y := mdifferentiableAt_snd
      exact (((h₁.mdifferentiableAt hy.1).comp y hfst).prodMk_space
        ((h₂.mdifferentiableAt hy.2).comp y hsnd)).mdifferentiableWithinAt
    · intro y hy
      have hfst : MDifferentiableAt 𝓘(ℂ,B.model × Z.model) 𝓘(ℂ,B.model)
          Prod.fst y :=
        (ContinuousLinearMap.fst ℂ B.model Z.model).differentiableAt.mdifferentiableAt
      have hsnd : MDifferentiableAt 𝓘(ℂ,B.model × Z.model) 𝓘(ℂ,Z.model)
          Prod.snd y :=
        (ContinuousLinearMap.snd ℂ B.model Z.model).differentiableAt.mdifferentiableAt
      exact (((h₁.mdifferentiableAt_symm hy.1).comp y hfst).prodMk
        ((h₂.mdifferentiableAt_symm hy.2).comp y hsnd)).mdifferentiableWithinAt
  have dgOn : DifferentiableOn ℂ g S := by
    intro y hy
    have hd₁ : MDifferentiableAt IX IX a.symm y :=
      (mdifferentiable_chart x).mdifferentiableAt_symm hy.1
    have hd₂ : MDifferentiableAt IP 𝓘(ℂ,B.model × Z.model) b (m (a.symm y)) :=
      bD.mdifferentiableAt hy.2.2
    exact (mdifferentiableAt_iff_differentiableAt.mp
      (hd₂.comp y ((dm _ hy.2.1).comp y hd₁))).differentiableWithinAt
  have smooth : ContDiffAt ℂ 1 g (a x) :=
    ((MultiComplexRegularity.differentiableOn_contDiffOn_complex oS dgOn).of_le (by simp)).contDiffAt
      (oS.mem_nhds ha)
  letI : FiniteDimensional ℂ (TangentSpace IX x) := inferInstanceAs (FiniteDimensional ℂ X.model)
  let d := mfderiv IX IP m x
  let de : X.model ≃L[ℂ] (B.model × Z.model) :=
    (LinearEquiv.ofBijective d.toLinearMap bij).toContinuousLinearEquiv
  have hd : HasFDerivAt g (de : X.model →L[ℂ] B.model × Z.model) (a x) := by
    have hh := (dm x hx).hasMFDerivAt.2
    simpa [g,a,b,writtenInExtChartAt,mfld_simps,extChartAt_prod,de,d] using! hh
  obtain ⟨c,hc,eq,C₁,C₂⟩ := Submersion.exists_biholomorphic_chart de smooth hd
  have C : c.MDifferentiable IX 𝓘(ℂ,B.model × Z.model) :=
    ⟨fun y hy => (mdifferentiableAt_iff_differentiableAt.mpr (C₁ y hy)).mdifferentiableWithinAt,
      fun y hy => (mdifferentiableAt_iff_differentiableAt.mpr (C₂ y hy)).mdifferentiableWithinAt⟩
  let e₀ := (a.trans c).trans b.symm
  let e := e₀.restrOpen (U ∩ m ⁻¹' b.source) oV
  have e₀D : e₀.MDifferentiable IX IP :=
    ((mdifferentiable_chart x).trans C).trans bD.symm
  have hv : x ∈ e₀.source :=
    ⟨⟨ax,hc⟩,by
      change c (a x) ∈ b.target
      rw [congrFun eq (a x)]
      change b (m (a.symm (a x))) ∈ b.target
      rw [a.left_inv ax]
      exact b.map_source bx⟩
  refine ⟨e,⟨hv,⟨hx,bx⟩⟩,fun y hy => hy.2.1,?_ ,?_⟩
  · intro y hy
    change b.symm (c (a y)) = m y
    rw [congrFun eq (a y)]
    change b.symm (b (m (a.symm (a y)))) = m y
    rw [a.left_inv hy.1.1.1,b.left_inv hy.2.2]
  · exact ⟨fun y hy => (e₀D.mdifferentiableAt hy.1).mdifferentiableWithinAt,
      fun y hy => (e₀D.mdifferentiableAt_symm hy.1).mdifferentiableWithinAt⟩

/-- The relative local normal form follows from ordinary local
holomorphic first integrals. No product trivialization is assumed. -/
def plaques_of_firstIntegrals (hf : MDifferentiable IX IB f)
    (L : ∀ x, FirstIntegral split Z x) :
    {P : PlaqueAtlas X B Z f // P.HorizontalFor split} := by
  classical
  let m (i : X.carrier) (x : X.carrier) := (f x,(L i).label x)
  have diff (i x : X.carrier) (hx : x ∈ (L i).domain) : MDifferentiableAt IX IP (m i) x :=
    (hf x).prodMk ((L i).holomorphic x hx)
  have df (x : X.carrier) (v : B.model) :
      mfderiv IX IB f x ((split x).val v) = v := (split x).property v
  have bj (i : X.carrier) : Function.Bijective (mfderiv IX IP (m i) i) := by
    have dl := (L i).holomorphic i (L i).center
    have h := (hf i).mfderiv_prod dl
    change Function.Bijective (mfderiv IX IP (fun x => (f x,(L i).label x)) i)
    rw [h]
    exact bijective_pair (mfderiv IX IB f i).toLinearMap
      (mfderiv IX IZ (L i).label i).toLinearMap (split i).val (df i)
      ((L i).kernel i (L i).center) (L i).onto
  choose e he sub same hol using fun i =>
    local_pair_IFT (L i).open_domain (L i).center (diff i) (bj i)
  let P : PlaqueAtlas X B Z f := {
    chart := e
    center := he
    projects i _ h := congrArg Prod.fst (same i h)
    forward i _ h := (hol i).mdifferentiableAt h
    inverse i _ h := (hol i).mdifferentiableAt_symm h }
  refine ⟨P,?_⟩
  intro i b z hb v
  let p (t : B.carrier) := (e i).symm (t,z)
  let x := p b
  have hp : MDifferentiableAt IB IX p b :=
    (P.inverse i (b,z) hb).comp b (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  have xsrc : x ∈ (e i).source := (e i).map_target hb
  have near : ∀ᶠ t in 𝓝 b, m i (p t) = (t,z) := by
    have h : ∀ᶠ t in 𝓝 b, (t,z) ∈ (e i).target :=
      (continuous_id.prodMk continuous_const).continuousAt ((e i).open_target.mem_nhds hb)
    filter_upwards [h] with t ht
    exact (same i ((e i).map_target ht)).symm.trans ((e i).right_inv ht)
  have h₁ : f ∘ p =ᶠ[𝓝 b] id := near.mono fun t ht => congrArg Prod.fst ht
  have h₂ : (L i).label ∘ p =ᶠ[𝓝 b] fun _ => z := near.mono fun t ht => congrArg Prod.snd ht
  have d₁ := mfderiv_comp b (hf x) hp
  have d₂ := mfderiv_comp b ((L i).holomorphic x (sub i xsrc)) hp
  rw [h₁.mfderiv_eq,mfderiv_id] at d₁
  rw [h₂.mfderiv_eq,mfderiv_const] at d₂
  let w := mfderiv IB IX p b v
  have hw : w ∈ LinearMap.ker (mfderiv IX IZ (L i).label x).toLinearMap :=
    (congrArg (fun a : B.model →L[ℂ] Z.model => a v) d₂).symm
  have hw' : w ∈ LinearMap.range (split x).val := ((L i).kernel x (sub i xsrc)) ▸ hw
  obtain ⟨u,hu⟩ := LinearMap.mem_range.mp hw'
  have hv : v = u := (congrArg (fun a : B.model →L[ℂ] B.model => a v) d₁).trans
    ((congrArg (mfderiv IX IB f x) hu.symm).trans (df x u))
  exact hu.symm.trans (congrArg (split x).val hv.symm)

end NonlinearHodge.PaperGeometry.FlatCharts
