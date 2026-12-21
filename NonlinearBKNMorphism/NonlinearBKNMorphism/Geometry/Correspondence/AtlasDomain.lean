import NonlinearBKNMorphism.Geometry.Correspondence.AtlasCenter
import NonlinearBKNMorphism.Geometry.Correspondence.AtlasBoxes
import NonlinearBKNMorphism.Geometry.Correspondence.AtlasUnion

/-!
# Saturated charts without properness

Two disjoint compact neighborhoods over the central base point supply
auxiliary charts. For a point of any nearby fiber one such neighborhood
misses the point. A local chart at that point uses a single open component
of the common domain. The auxiliary chart supplies all other components
without identifying any two points.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Coupling Sections LocalField TopologicalSpace Global Filter Set ComplexCoordinates
open scoped Topology Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates

universe u v w z j

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y} {J : TotalJ P}

local instance patchBaseRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance patchRealBase : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S

local notation "E" => B × V
local notation "IR" => 𝓘(ℝ,B × V)
local notation "IC" => 𝓘(ℂ,B × V)

open Suspension.PathCover


namespace LocalAtlas

variable (A : BaseCover J) (hA : A.toCover.Smooth)
set_option maxHeartbeats 1000000
local notation "k" => chartAt B


private theorem compat_congr {p q : OpenPartialHomeomorph E X} {L R : Set E} {s : S}
    (h : Compatible J s p L) (hr : IsOpen R) (he : EqOn q p R) (hle : R ⊆ L) :
    Compatible J s q R := by
  intro t ht
  have hq : (q : E → X) =ᶠ[𝓝 t] p := (hr.eventually_mem ht).mono fun _ hp => he hp
  have hd : D E E q t = D E E p t := hq.mfderiv_eq
  rw [he ht,hd]
  exact h t (hle ht)

private def Auxiliary (I : TotalJ P) (s : S) (L : Set B) (O : Set X) : Prop :=
  ∃ p : OpenPartialHomeomorph E X,
    RegularPatch E p (L ×ˢ Metric.ball (0 : V) 1) ∧
    MapsTo p (L ×ˢ Metric.ball (0 : V) 1) O ∧ Compatible I s p p.source

omit [FiniteDimensional ℂ B] [FiniteDimensional ℝ V] [T2Space X]
  [SecondCountableTopology X] [IsManifold 𝓘(ℝ,B × V) ∞ X] in
private theorem regular {p : OpenPartialHomeomorph E X} {L : Set E} (h : L ⊆ p.source)
    (f : ContMDiffOn IR IR ∞ p p.source) (g : ContMDiffOn IR IR ∞ p.symm p.target) :
    RegularPatch E p L :=
  ⟨h,f.mono h,g.mono (by rintro _ ⟨t,ht,rfl⟩; exact p.map_source (h ht))⟩

include hA in
private theorem small (s : S) (x : X) (hx : P.f x = s)
    (O : Set X) (ho : O ∈ 𝓝 x) :
    ∃ L : Set B, L ∈ 𝓝 (0 : B) ∧ Auxiliary J s L O := by
  have hm : P.f x ∈ (k s).source := hx.symm ▸ mem_chart_source _ _
  obtain ⟨L,hL,hw⟩ := local_product A hA s x hm O ho
  obtain ⟨p,_,hd,hm,f,g,hc⟩ := hw 0 1 one_pos
  rw [hx,sub_self] at hL
  exact ⟨L,hL,p,regular hd f g,hm,hc⟩

include hA in
private theorem auxiliary [Nontrivial V] (x : X) :
    ∃ L : Set B, IsOpen L ∧ (0 : B) ∈ L ∧
      ∀ y : X, ∃ O : Set X, Oᶜ ∈ 𝓝 y ∧ Auxiliary J (P.f x) L O := by
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (B × V) X
  obtain ⟨x',hx',hne⟩ := two_points A hA x
  obtain ⟨O,T,ho,ht,hco,hct,hd⟩ := t2_separation_compact_nhds hne
  obtain ⟨D,hD,p,hp,hpO,hpc⟩ := small A hA _ x rfl O ho
  obtain ⟨W,hW,q,hq,hqT,hqc⟩ := small A hA _ x' hx' T ht
  obtain ⟨L,hL,hopen,h0⟩ := mem_nhds_iff.mp (inter_mem hD hW)
  refine ⟨L,hopen,h0,?_⟩
  intro y
  by_cases hy : y ∈ O
  · have sub : L ×ˢ Metric.ball (0 : V) 1 ⊆ W ×ˢ Metric.ball 0 1 :=
      fun _ h => ⟨(hL h.1).2,h.2⟩
    exact ⟨T,hct.isClosed.isOpen_compl.mem_nhds (disjoint_left.mp hd hy),
      q,hq.mono sub,fun _ h => hqT (sub h),hqc⟩
  have sub : L ×ˢ Metric.ball (0 : V) 1 ⊆ D ×ˢ Metric.ball 0 1 :=
    fun _ h => ⟨(hL h.1).1,h.2⟩
  exact ⟨O,hco.isClosed.isOpen_compl.mem_nhds hy,p,hp.mono sub,fun _ h => hpO (sub h),hpc⟩

include hA in
theorem common_domain [Nontrivial V] (x : X) :
    ∃ (L : Set B) (U : Opens E), (0 : B) ∈ L ∧
      (∀ t ∈ U, t.1 ∈ L) ∧
      ∀ y : X, P.f y ∈ (k (P.f x)).source →
        k (P.f x) (P.f y) - k (P.f x) (P.f x) ∈ L →
        ∃ p : OpenPartialHomeomorph E X,
          (↑U : Set E) = p.source ∧ RegularPatch E p p.source ∧
          Compatible J (P.f x) p U ∧ ∃ t ∈ U, p t = y := by
  have : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  obtain ⟨L,hL,h0,aux⟩ := auxiliary A hA x
  obtain ⟨U,hU,boxes⟩ := atlas_boxes (F := V) L hL
  refine ⟨L,U,h0,fun _ ht => (hU ht).1,?_⟩
  intro y hy hb
  obtain ⟨O,ho,q,hq,hqO,hqc⟩ := aux y
  obtain ⟨W,hW,hw⟩ := local_product A hA _ y hy _ ho
  obtain ⟨D,z,r,T,hd,hb',hdw,hr,ht,hdt,he⟩ := boxes _ hb W hW
  obtain ⟨p,hp₀,hp,hpo,f,g,hpc⟩ := hw z r hr
  let M := D ×ˢ Metric.ball z r
  have hM : IsOpen M := hd.prod Metric.isOpen_ball
  have hMW : M ⊆ W ×ˢ Metric.ball z r := fun _ h => ⟨hdw h.1,h.2⟩
  have hT : T ⊆ L ×ˢ Metric.ball (0 : V) 1 :=
    fun _ h => hU (he.symm ▸ Or.inr h)
  have hi : Disjoint (p '' M) (q '' T) := by
    apply disjoint_left.mpr
    rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,eq⟩
    exact hpo (hMW ha) (eq ▸ hqO (hT hb))
  obtain ⟨l,hl,hlr,hlp,hlq⟩ :=
    (regular (hMW.trans hp) f g).union (hq.mono hT) hM ht hdt hi
  refine ⟨l,he.trans hl.symm,hlr,?_,?_⟩
  · intro t hu
    rcases he ▸ (show t ∈ (U : Set E) from hu) with h|h
    · exact compat_congr hpc hM hlp (hMW.trans hp) t h
    · exact compat_congr hqc ht hlq (hT.trans hq.1) t h
  · have hm : (k (P.f x) (P.f y) - k (P.f x) (P.f x),z) ∈ M :=
      ⟨hb',Metric.mem_ball_self hr⟩
    exact ⟨_,(show _ ∈ (U : Set E) from he.symm ▸ Or.inl hm),(hlp hm).trans hp₀⟩

end LocalAtlas
end NonlinearBKNMorphism.Graphs.Hamiltonian
