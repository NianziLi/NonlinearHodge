import ComplexFiberBundle.Geometry.HodgeVariation.PullbackHiggsJets

noncomputable section
open Set Filter LieAlgebra
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
open TensorJet

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {Q S Z G ν η ι : Type*} [TopologicalSpace Q] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {j : CurveAtlas S ι} {J : AdjointFrames j L} {D : PrincipalJet J}
    {P : HiggsData J} {A : Atlas Q (ℂ × Z) S G ν} {H : Charts G Z η} {e : η}


namespace Coordinates
variable (C : Coordinates A H e D) (hg : ComplexSemisimple H e)
    {X : ν → ℂ × Z → ℂ × Z} (hX : Field A X)
    {p : FixedTensor ν (ℂ × Z) Z} (hn : C.Normal P p)
    {a b : FrameDeformation P D} {v w : Values A Z}
    (hv : C.Reads P v a) (hw : C.Reads P w b)
    (he : v - w = fixedOrbit A p ⟨X,hX⟩)

variable (M : HitchinConnection P D)

include hg hn in
theorem equal_tangent {v w : Values A Z} {s t : semiharmonicTriples P}
    (hr : C.Reads P v (semiJet M s)) (hs : C.Reads P w (semiJet M t))
    (ho : v - w ∈ LinearMap.range (fixedOrbit A p)) :
    tangentClass M s = tangentClass M t := by
  obtain ⟨⟨Y,hy⟩,he⟩ := ho
  have h : Field A Y := hy
  apply (tangentClass_eq_iff M s t).mpr
  refine ⟨C.projected hg h,C.term hg h,fun i z hz => ?_⟩
  obtain ⟨u,r,hw',hr',hs'⟩ := C.pull_structure hg h hn hr hs he.symm i z hz
  exact ⟨u,r,hw',hr',hs',C.pull_higgs hg h hn hr hs he.symm i z hz⟩

omit [IsTopologicalGroup G] [FiniteDimensional ℂ Z] in
include hn in
theorem rotate_reads {v : Values A Z} {s : semiharmonicTriples P}
    (hr : C.Reads P v (semiJet M s)) :
    C.Reads P (fixedI A p v) (semiJet M (Complex.I • s)) := by
  intro i z hz r
  let f := v (C.idx i) (C.origin i z hz)
  obtain ⟨hm,hb,hp⟩ := hr i z hz
  have he : (r (1,0)).1 = Complex.I • (f (1,0)).1 :=
    (hn.complex i z hz).self_of_nhds _
  refine ⟨?_,?_,fun u => ?_⟩
  · rw [he]
    exact congrArg (fun y : ℂ => Complex.I * y) hm
  · rw [he,Prod.smul_snd,map_smul]
    change C.τ (f (1,0)).1.2 = s.val.2.1.val i z - s.val.1 i z • M.A i z at hb
    change Complex.I • C.τ (f (1,0)).1.2 =
      Complex.I • s.val.2.1.val i z - (Complex.I * s.val.1 i z) • M.A i z
    rw [hb,smul_sub,smul_smul]
  · change C.τ (Complex.I • (f (u,0)).2) =
      u • (Complex.I • s.val.2.2.val i z) +
      (star u) • ((Complex.I * s.val.1 i z) • higgsPart P i z)
    have hu : C.τ (f (u,0)).2 = u • s.val.2.2.val i z +
        (star u) • (s.val.1 i z • higgsPart P i z) := hp u
    rw [map_smul,hu,smul_add,smul_comm Complex.I u,smul_comm Complex.I (star u),
      smul_smul Complex.I]

/-- A representative determines the velocity up to an actual infinitesimal
pullback. No constraint is imposed on the gauge chosen in an unfolding. -/
def Represents (M : HitchinConnection P D) (p : FixedTensor ν (ℂ × Z) Z)
    (v : Values A Z) (s : semiharmonicTriples P) : Prop :=
  ∃ r, v - r ∈ LinearMap.range (fixedOrbit A p) ∧ C.Reads P r (semiJet M s)

omit [IsTopologicalGroup G] [FiniteDimensional ℂ Z] in
theorem fixed_preserves {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (hp : fixedPair A H e F p) {r : Values A Z}
    (hr : r ∈ LinearMap.range (fixedOrbit A p)) :
    fixedI A p r ∈ LinearMap.range (fixedOrbit A p) := by
  have hu : (0 : Fin 0 → ℂ) ∈ (Set.univ : Set (Fin 0 → ℂ)) := Set.mem_univ _
  have he := fixedOrbit_eq hp.1 hu
  change fixedOrbit A p = _ at he
  rw [he] at hr ⊢
  exact I_preserves hp.1 hu hr

include hg hn in
/-- A relation of actual tensor velocities modulo equivariant pullback
identifies their classes in the semiharmonic tangent. The rotation
corresponds to multiplication of all three coefficients by i. -/
theorem orbit_semiharmonic {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (hp : fixedPair A H e F p) {v w : Values A Z} {s t : semiharmonicTriples P}
    (hr : C.Represents M p v s) (hs : C.Represents M p w t) :
    (v - w ∈ LinearMap.range (fixedOrbit A p) → tangentClass M s = tangentClass M t) ∧
    (fixedI A p v - w ∈ LinearMap.range (fixedOrbit A p) →
      Complex.I • tangentClass M s = tangentClass M t) := by
  obtain ⟨v',hv',hv⟩ := hr
  obtain ⟨w',hw',hw⟩ := hs
  let R := LinearMap.range (fixedOrbit A p)
  constructor
  · intro h
    apply C.equal_tangent hg hn M hv hw
    have hy := R.add_mem (R.sub_mem h hv') hw'
    rwa [show v - w - (v - v') + (w - w') = v' - w' by abel] at hy
  · intro h
    rw [← map_smul]
    apply C.equal_tangent hg hn M (C.rotate_reads hn M hv) hw
    have hx := fixed_preserves hp hv'
    rw [map_sub] at hx
    have hy := R.add_mem (R.sub_mem h hx) hw'
    rwa [show fixedI A p v - w - (fixedI A p v - fixedI A p v') + (w - w') =
      fixedI A p v' - w' by abel] at hy

end Coordinates

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
end
