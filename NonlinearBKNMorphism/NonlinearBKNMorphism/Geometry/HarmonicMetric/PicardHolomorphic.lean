import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import NonlinearBKNMorphism.Geometry.HarmonicMetric.PicardModification

/-!
# Holomorphicity across the exceptional fiber

Away from the branch the transition is a conjugate of the Poincaré
factor. At the branch both indices necessarily refer to the modified
frame. The divided difference then has a removable singularity.
-/

noncomputable section
open Complex Set Filter Topology
open scoped Manifold ContDiff Classical
namespace NonlinearBKNMorphism.Polarized.Jumping.Ruled
open Examples Poincare
local notation "J" => 𝓘(ℂ,ℂ)
local notation "K" => 𝓘(ℂ,ℂ × ℂ)
local notation "V" => ℂ × ℂ
set_option maxHeartbeats 800000

namespace Branch
variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] (B : Branch S)

theorem hol_central (c : ℂ) (hc : c ∈ Square.lattice) (z : ℂ) (v : V) :
    ContMDiffAt ((J).prod J) K ∞
      (fun p : S × ℂ => B.transport B.o B.o c p.1 p.2 v) (B.o,z) := by
  obtain ⟨m,hm⟩ := ((Square.lattice_iff _).mp hc).1
  have ht : ContMDiffAt ((J).prod J) J ∞ (fun p : S × ℂ => B.t p.1) (B.o,z) :=
    (B.t_hol _ (B.mem B.o)).comp (B.o,z) contMDiffAt_fst
  have hs := Lattice.shear_smooth_of_mem m (B.good _ (B.mem B.o))
  have hp : ContDiffAt ℂ ∞ (fun t => Lattice.a t ^ (2*m)) (B.t B.o) := by
    have ha : ContDiffAt ℂ ∞ Lattice.a (B.t B.o) := by
      unfold Lattice.a
      exact (show ContDiffAt ℂ ∞ Lattice.plus _ by unfold Lattice.plus; fun_prop).div
        (by unfold Lattice.minus; fun_prop) (B.good _ (B.mem B.o)).2
    have hn : Lattice.a (B.t B.o) ≠ 0 := div_ne_zero (B.good _ (B.mem B.o)).1 (B.good _ (B.mem B.o)).2
    cases e : 2*m with
    | ofNat n => simpa using ha.pow n
    | negSucc n =>
      simp only [zpow_negSucc]
      exact (ha.pow _).inv (pow_ne_zero _ hn)
  refine (contMDiffAt_const (c := v.1) |>.prodMk_space
    (((hs.contMDiffAt.comp (B.o,z) ht).mul (contMDiffAt_const (c := v.1))).add
      ((hp.contMDiffAt.comp (B.o,z) ht).mul (contMDiffAt_const (c := v.2))))).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.eventually ((B.isOpen B.o).eventually_mem (B.mem B.o))]
    with p h
  exact B.central_transport hm h p.2 v

private theorem fstSM {x : V} : ContMDiffAt K J ∞ Prod.fst x := contDiffAt_fst.contMDiffAt
private theorem sndSM {x : V} : ContMDiffAt K J ∞ Prod.snd x := contDiffAt_snd.contMDiffAt

variable [T2Space S]
theorem hol_pair {s i : S} (hi : s ∈ B.U i) (h : s ≠ B.o) (z : ℂ) (v : V) :
    ContMDiffAt ((J).prod J) K ∞ (fun p : S × ℂ => B.toPair i p.1 v) (s,z) := by
  by_cases e : i = B.o
  · subst i
    have ht : ContMDiffAt ((J).prod J) J ∞ (fun p : S × ℂ => B.t p.1) (s,z) :=
      (B.t_hol _ hi).comp (s,z) contMDiffAt_fst
    refine ((contMDiffAt_const (c := v.1) |>.add (ht.mul (contMDiffAt_const (c := v.2)))).prodMk_space
      (contMDiffAt_const (c := v.1))).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually (eventually_ne_nhds h)] with p hp
    rw [toPair, ite_eq_left ⟨rfl,hp⟩]
    rfl
  · simp only [toPair,e,false_and,ite_false]
    exact contMDiffAt_const

theorem hol_restore {s i : S} (hi : s ∈ B.U i) (h : s ≠ B.o) (z : ℂ)
    {v : S × ℂ → V} (hv : ContMDiffAt ((J).prod J) K ∞ v (s,z)) :
    ContMDiffAt ((J).prod J) K ∞ (fun p : S × ℂ => B.ofPair i p.1 (v p)) (s,z) := by
  by_cases e : i = B.o
  · subst i
    have ht : ContMDiffAt ((J).prod J) J ∞ (fun p : S × ℂ => B.t p.1) (s,z) :=
      (B.t_hol _ hi).comp (s,z) contMDiffAt_fst
    refine ((sndSM.comp (s,z) hv).prodMk_space (((fstSM.comp (s,z) hv).sub (sndSM.comp (s,z) hv)).div₀ ht (B.t_ne _ hi h))).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually (eventually_ne_nhds h)] with p hp
    rw [ofPair, ite_eq_left ⟨rfl,hp⟩]
    rfl
  · simp only [ofPair,e,false_and,ite_false]
    exact hv

theorem hol_transport (i j s : S) (hi : s ∈ B.U i) (hj : s ∈ B.U j)
    (c : ℂ) (hc : c ∈ Square.lattice) (z : ℂ) (v : V) :
    ContMDiffAt ((J).prod J) K ∞ (fun p : S × ℂ => B.transport i j c p.1 p.2 v) (s,z) := by
  by_cases h : s = B.o
  · subst s
    rw [B.unique i hi,B.unique j hj]
    exact B.hol_central c hc z v
  have hw : ContMDiffAt ((J).prod J) J ∞ (fun p : S × ℂ => B.w i p.1) (s,z) :=
    (B.hol i s hi).comp (s,z) contMDiffAt_fst
  have hg : ContMDiffAt ((J).prod J) J ∞
      (fun p : S × ℂ => g c (B.w j p.1 - B.w i p.1) p.2 (B.w i p.1)) (s,z) := by
    refine ((g_smooth c (B.w j s - B.w i s)).contDiffAt.contMDiffAt.comp (s,z)
      (contMDiffAt_snd.prodMk_space hw)).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually (B.diff_constant i j s hi hj)] with p hp
    rw [hp]
    rfl
  have hp := B.hol_pair hi h z v
  apply B.hol_restore hj h z (v := fun p => diagonal
    (g c (B.w j p.1 - B.w i p.1) p.2 (B.w i p.1) ^ 2) (B.toPair i p.1 v))
  exact ((hg.pow 2).mul (fstSM.comp (s,z) hp)).prodMk_space (sndSM.comp (s,z) hp)

def atlas : Atlas S where
  U := B.U
  isOpen := B.isOpen
  mem := B.mem
  change := B.transport
  identity := B.transport_id
  comp := B.transport_comp
  hol := B.hol_transport

end Branch
end NonlinearBKNMorphism.Polarized.Jumping.Ruled
