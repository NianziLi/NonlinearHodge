import NonlinearBKNMorphism.Algebra.LieTheory.CartanCoordinatesOnCosets
import NonlinearBKNMorphism.Algebra.LieTheory.HomotopyCubeLift
import NonlinearBKNMorphism.Algebra.LieTheory.CubeFixedPoint

/-! Maximal compactness in Proposition 5.28.

Instead of using the mod-two fundamental class, lift a contraction of
the compact quotient and encode the lift by a finite cube. For an element
outside the subgroup, right multiplication of the lifted representatives
would then yield a fixed-point-free self-map of that cube. -/

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn

namespace ComplexFiberBundle.Algebra.LieGroups
open CubeSections

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

/-- A compact contractible homogeneous space of a finite-dimensional Lie
group with local continuous sections is a point. -/
theorem compactQuotient (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {A : Type*} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [ChartedSpace V A]
    (B : Subgroup A) [CompactSpace (A ⧸ B)] [T2Space (A ⧸ B)] [ContractibleSpace (A ⧸ B)]
    (sec : ∀ y : A ⧸ B, ∃ s : A ⧸ B → A,
      ∀ᶠ z in 𝓝 y, ContinuousAt s z ∧ (QuotientGroup.mk (s z) : A ⧸ B) = z) :
    B = ⊤ := by
  let proj : A → A ⧸ B := QuotientGroup.mk
  have hproj : Continuous proj := QuotientGroup.continuous_mk
  have act (a : A) : a • proj 1 = proj a := by
    change proj (a * 1) = proj a
    rw [mul_one]
  have localSec : ∀ y : A ⧸ B, ∃ s : A ⧸ B → A,
      ∀ᶠ z in 𝓝 y, ContinuousAt s z ∧ s z • proj 1 = z := by
    intro y
    obtain ⟨s,hs⟩ := sec y
    exact ⟨s,hs.mono fun z hz => ⟨hz.1,(act _).trans hz.2⟩⟩
  obtain ⟨u,⟨n,a,b,ha,hcube,hb,e⟩,hu⟩ := sectionThroughCube V (proj 1) localSec
  have rightInv (x : A ⧸ B) : proj (b (a x)) = x := by
    rw [e,← act,hu]
  apply top_unique
  intro y _
  let f : (Fin n → ℝ) → (Fin n → ℝ) := fun z => a (proj (b z * y))
  have hf : ContinuousOn f (Icc 0 1) :=
    ha.comp_continuousOn (hproj.comp_continuousOn (hb.mul continuousOn_const))
  obtain ⟨z,_,hz⟩ := cubeFixedPoint f hf (fun _ _ => hcube _)
  have p : proj (b z) = proj (b z * y) := by
    calc
      proj (b z) = proj (b (f z)) := by rw [hz]
      _ = proj (b z * y) := rightInv _
  have h : (b z)⁻¹ * (b z * y) ∈ B := QuotientGroup.eq.mp p
  rwa [inv_mul_cancel_left] at h

private theorem contractibleRetract {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ContractibleSpace Y] (i : X → Y) (p : Y → X) (hi : Continuous i)
    (hp : Continuous p) (h : Function.LeftInverse p i) : ContractibleSpace X := by
  apply (contractible_iff_id_nullhomotopic X).mpr
  have e : (ContinuousMap.mk p hp).comp ((ContinuousMap.id Y).comp ⟨i,hi⟩) =
      ContinuousMap.id X := ContinuousMap.ext h
  rw [← e]
  exact ((id_nullhomotopic Y).comp_left ⟨i,hi⟩).comp_right ⟨p,hp⟩

private theorem compactFactor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {G : Type*} [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G] [ChartedSpace E G]
    (L : Subgroup G) [CompactSpace L] (B : Subgroup L) [hB : IsClosed (B : Set L)]
    [ContractibleSpace (G ⧸ B.map L.subtype)] (hc : HasCartanCosetDiffeomorphism E L B) :
    B = ⊤ := by
  obtain ⟨D,V,W,U,a,b,c,_,mL,_,_,mQ,_,_,_,sec,_,g,hg,_,j,hj,inv,_⟩ := hc
  let _ := a
  let _ := b
  let _ := c
  let _ : IsManifold 𝓘(ℝ,V) ∞ L := mL
  let _ : IsManifold 𝓘(ℝ,W) ∞ (L ⧸ B) := mQ
  let _ : ContractibleSpace (L ⧸ B) :=
    contractibleRetract (fun x => g (0,x)) (fun y => (j y).2)
      (hg.continuous.comp (continuous_const.prodMk continuous_id))
      (continuous_snd.comp hj.continuous) (fun x => congrArg Prod.snd (inv (0,x)))
  have : T2Space (L ⧸ B) := by
    let p : L → L ⧸ B := QuotientGroup.mk
    have hp : IsOpenQuotientMap p := QuotientGroup.isOpenQuotientMap_mk
    rw [t2_iff_isClosed_diagonal,← (hp.prodMap hp).isQuotientMap.isCoinducing.isClosed_preimage]
    have he : Prod.map p p ⁻¹' diagonal (L ⧸ B) =
        (fun z : L × L => z.1⁻¹ * z.2) ⁻¹' (B : Set L) :=
      Set.ext (fun _ => QuotientGroup.eq)
    rw [he]
    exact hB.preimage (continuous_fst.inv.mul continuous_snd)
  apply compactQuotient V B
  intro y
  obtain ⟨s,hs,he⟩ := sec y
  have h₀ : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,V) 0 s y := hs.of_le bot_le
  obtain ⟨D,hD,hd⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by simp)).mp h₀
  refine ⟨s,?_⟩
  filter_upwards [he,isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hD)] with x hx hx'
  exact ⟨(hd.contMDiffAt (mem_interior_iff_mem_nhds.mp hx')).continuousAt,hx⟩

/-- A compact subgroup with contractible coset space coincides with
every maximal compact subgroup containing it. -/
theorem contractibleQuotientForcesMaximality
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ConnectedSpace G] [ChartedSpace E G]
    [IsManifold 𝓘(ℂ,E) ∞ G]
    (hG : IsComplexReductive E G) (K : Subgroup G) (hK : IsCompact (K : Set G))
    [ContractibleSpace (G ⧸ K)] (L : Subgroup G) (hL : IsMaximalCompact L)
    (h : K ≤ L) : K = L := by
  let _ : IsTopologicalGroup G := {
    continuous_mul := hG.1.continuous
    continuous_inv := hG.2.1.continuous }
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ : CompactSpace L := isCompact_iff_compactSpace.mp hL.1
  let B := K.subgroupOf L
  have e : B.map L.subtype = K := Subgroup.map_subgroupOf_eq_of_le h
  let _ : IsClosed (B : Set L) := hK.isClosed.preimage continuous_subtype_val
  let _ : ContractibleSpace (G ⧸ B.map L.subtype) := by rw [e]; infer_instance
  have hc := (cartanCoordinatesOnCosets hG L hL).1 B (by infer_instance)
  have hb := compactFactor (E := E) L B hc
  exact le_antisymm h (fun x hx => show (⟨x,hx⟩ : L) ∈ B from hb.symm ▸ Subgroup.mem_top _)

end ComplexFiberBundle.Algebra.LieGroups
end
