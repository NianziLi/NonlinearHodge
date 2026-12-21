import NonlinearBKNMorphism.Geometry.Subfibrations.ProductSmooth
import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianAtlas

/-! # Pulling back smooth bundle charts over entire base neighborhoods -/

open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21
open NonlinearBKNMorphism.Graphs.ComplexCoordinates
open Filter Set

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.Cartesian

universe u v w z a

variable {D B V : Type u} {M : Type a} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ,D) ∞ M]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]

  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]

variable (P : ComplexFiberBundleOver B V X S Y) (p : M → S)
    (hp : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,B) ∞ p)

local notation "IM" => 𝓘(ℝ,D)
local notation "IX" => 𝓘(ℝ,B × V)
local notation "IE" => 𝓘(ℝ,D × V)
local notation "IS" => 𝓘(ℝ,B)

theorem smooth_trivialization (y : M) :
    letI := atlas P p hp
    ∃ (A : Set M) (e : OpenPartialHomeomorph (Cartesian p P.f) (M × Y)),
      y ∈ A ∧ SmoothTrivialization (B := D) (V := V) («over» p P.f) A e := by
  classical
  let _ := atlas P p hp
  obtain ⟨U,e,hy,he⟩ := P.locallyTrivial (p y)
  let A := p ⁻¹' U
  let L := («over» p P.f) ⁻¹' A
  let R := A ×ˢ (univ : Set Y)
  let d (w : M × Y) := (p w.1,w.2)
  let b (w : M × Y) := (w.1, e.symm (d w))
  have f := smooth P p hp
  obtain ⟨ha,hb⟩ := trivialization_smooth he
  have hm (w : M × Y) (hw : w ∈ R) : d w ∈ e.target := by
    rw [he.target_eq]
    exact ⟨hw.1,mem_univ _⟩
  have hn (z : Cartesian p P.f) (hz : z ∈ L) : z.val.2 ∈ e.source := by
    rw [he.source_eq,mem_preimage,← z.property]
    exact hz
  have h (w : M × Y) (hw : w ∈ R) : p (b w).1 = P.f (b w).2 :=
    (congrArg Prod.fst (e.right_inv (hm w hw))).symm.trans
      (he.over_base _ (e.map_target (hm w hw)))
  let l (z : Cartesian p P.f) := (z.val.1, (e z.val.2).2)
  let r (w : M × Y) : Cartesian p P.f :=
    if a : w ∈ R then ⟨b w,h w a⟩ else ⟨(y,(P.surjective (p y)).choose),
      (P.surjective (p y)).choose_spec.symm⟩
  have hr (w : M × Y) (hw : w ∈ R) : (r w).val = b w := by simp [r,hw]
  have oa : IsOpen A := he.open_base.preimage hp.continuous
  have ol : IsOpen L := oa.preimage f.left.continuous
  have or' : IsOpen R := oa.prod isOpen_univ
  have sl : ContMDiffOn IE ((IM).prod 𝓘(ℝ,V)) ∞ l L := by
    intro z hz
    have g := (ha.contMDiffAt (e.open_source.mem_nhds (hn z hz))).comp z (f.right z)
    exact ((f.left z).prodMk g.snd).contMDiffWithinAt
  have sr : ContMDiffOn ((IM).prod 𝓘(ℝ,V)) IE ∞ r R := by
    intro w hw
    have hd : ContMDiffAt ((IM).prod 𝓘(ℝ,V)) ((IS).prod 𝓘(ℝ,V)) ∞ d w :=
      ((hp _).comp w contMDiffAt_fst).prodMk contMDiffAt_snd
    have g := (hb.contMDiffAt (e.open_target.mem_nhds (hm w hw))).comp w hd
    have h₁ : ContMDiffAt ((IM).prod 𝓘(ℝ,V)) IM ∞ Prod.fst w := contMDiffAt_fst
    have eq : Subtype.val ∘ r =ᶠ[𝓝 w] b :=
      (or'.eventually_mem hw).mono fun _ hw' => hr _ hw'
    apply ContMDiffAt.contMDiffWithinAt
    exact f.mapAt (h₁.congr_of_eventuallyEq (eq.mono fun _ a => congrArg Prod.fst a))
      (g.congr_of_eventuallyEq (eq.mono fun _ a => congrArg Prod.snd a))
  let k : OpenPartialHomeomorph (Cartesian p P.f) (M × Y) :=
    { toFun := l
      invFun := r
      source := L
      target := R
      map_source' := fun _ hz => ⟨hz,mem_univ _⟩
      map_target' := fun w hw => by
        change (r w).val.1 ∈ A
        rw [hr w hw]
        exact hw.1
      left_inv' := fun z hz => by
        apply Subtype.ext
        rw [hr (l z) ⟨hz,mem_univ _⟩]
        have hd : d (l z) = e z.val.2 :=
          Prod.ext (z.property.trans (he.over_base _ (hn _ hz)).symm) rfl
        exact Prod.ext rfl ((congrArg e.symm hd).trans (e.left_inv (hn _ hz)))
      right_inv' := fun w hw => by
        change ((r w).val.1,(e (r w).val.2).2) = w
        rw [hr _ hw]
        have eq := congrArg Prod.snd (e.right_inv (hm w hw))
        exact Prod.ext rfl eq
      open_source := ol
      open_target := or'
      continuousOn_toFun := sl.continuousOn
      continuousOn_invFun := sr.continuousOn }
  exact ⟨A,k,hy,trivialization_of_smooth oa rfl rfl (fun _ _ => rfl) sl sr⟩

end NonlinearBKNMorphism.Subfibrations.Cartesian
