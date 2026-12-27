-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B6Factor

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppAB6

open IsingOrderedGap.AppAFull
open IsingOrderedGap.RandomCurrentMeet
open IsingOrderedGap.AppBB3Collapsed

section TwoCurrentModel

variable {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V]

/-! Sum one event by the cluster of either marked vertex. -/

lemma eventMass_congr (G : B6Graph V) (x y : V) {Q T : B6Config V → B6Config V → Prop}
    (h : ∀ n m, hasExactSources G Finset.univ n x y → (Q n m ↔ T n m)) :
    eventMass G Finset.univ x y Q = eventMass G Finset.univ x y T := by
  unfold eventMass
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
  by_cases hn : hasExactSources G Finset.univ n x y
  · simp only [hn, true_and, h n m hn]
  · simp only [hn, false_and, ↓reduceIte]

lemma eventMass_zero (G : B6Graph V) (x y : V) {Q : B6Config V → B6Config V → Prop}
    (h : ∀ n m, hasExactSources G Finset.univ n x y → ¬ Q n m) :
    eventMass G Finset.univ x y Q = 0 := by
  unfold eventMass
  refine Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun m _ => ?_
  exact ite_eq_right fun hp => h n m hp.1 hp.2.2

lemma eventMass_partition (G : B6Graph V) (x y t : V) (Q : B6Config V → B6Config V → Prop) :
    eventMass G Finset.univ x y Q =
      ∑ D : Finset V, eventMass G Finset.univ x y
        (fun n m => clusterIn G Finset.univ {t} n m = D ∧ Q n m) := by
  unfold eventMass
  rw [← sum_comm_3]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_eq_single (clusterIn G Finset.univ {t} n m)]
  · simp only [true_and]
  · intro D _ hD
    exact ite_eq_right fun h => hD h.2.2.1.symm
  · exact fun h => absurd (Finset.mem_univ _) h

lemma cluster_hits_iff (G : B6Graph V) (S : Finset (FgEdge V)) (g : V) (B : Finset V)
    (n m : B6Config V) :
    (clusterIn G S {g} n m ∩ B).Nonempty ↔ G.setsConnectedIn S n m {g} B := by
  constructor
  · rintro ⟨b,h⟩
    obtain ⟨hc,hb⟩ := Finset.mem_inter.mp h
    exact ⟨g, Finset.mem_singleton_self _, b, hb, (mem_cluster_single G S g b n m).mp hc⟩
  · rintro ⟨a,ha,b,hb,hc⟩
    rw [Finset.mem_singleton.mp ha] at hc
    exact ⟨b,Finset.mem_inter.mpr ⟨(mem_cluster_single G S g b n m).mpr hc,hb⟩⟩

lemma connect_as_mass (F : FiniteGraph V) (g t : V) (D B : Finset V) (hg : g ∉ D) :
    let G := fgEdgeGraph F
    let O := edgesOut G Finset.univ D
    twoCurrConnectProb F g D B =
      eventMass G O t t (fun n m => G.setsConnectedIn O n m {g} (B \ D)) /
        currentZ (F.deleteVertices D) ^ 2 := by
  intro G O
  unfold twoCurrConnectProb
  rw [ite_eq_right hg]
  dsimp only
  unfold eventMass currentZ
  congr 1
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
  simp only [hasExactSources_self_iff, O, G]

private def markedEvent (G : B6Graph V) (g x : V) (B : Finset V)
    (n m : B6Config V) : Prop :=
  g ∉ clusterIn G Finset.univ {x} n m ∧ G.setsConnectedIn Finset.univ n m {g} B

private lemma marked_g_iff (G : B6Graph V) (g x y : V) (B C : Finset V)
    (n m : B6Config V) (hn : hasExactSources G Finset.univ n x y)
    (hc : clusterIn G Finset.univ {g} n m = C) :
    markedEvent G g x B n m ↔ (C ∩ B).Nonempty ∧ x ∉ C ∧ y ∉ C := by
  have hx : g ∉ clusterIn G Finset.univ {x} n m ↔ x ∉ C := by
    rw [← hc, mem_cluster_single, mem_cluster_single]
    exact not_congr ⟨G.connectedIn_symm _ n m, G.connectedIn_symm _ n m⟩
  unfold markedEvent
  rw [hx, ← cluster_hits_iff, hc]
  refine ⟨fun h => ⟨h.2, h.1, ?_⟩, fun h => ⟨h.2.1, h.1⟩⟩
  intro hy
  have hxy := (sources_mem_cluster G x y n m hn rfl).2
  rw [mem_cluster_single] at hxy
  rw [← hc, mem_cluster_single] at hy
  apply h.1
  rw [← hc, mem_cluster_single]
  exact hy.trans (G.connectedIn_symm _ n m hxy)


private lemma expose_ghost (F : FiniteGraph V) (g x y : V) (B C : Finset V) :
    let G := fgEdgeGraph F
    eventMass G Finset.univ x y
      (fun n m => clusterIn G Finset.univ {g} n m = C ∧ markedEvent G g x B n m) /
        currentZ F ^ 2 =
      if (C ∩ B).Nonempty then compWeightEdge F g g C * F.pairDeleted C x y else 0 := by
  intro G
  by_cases h : g ∈ C ∧ (C ∩ B).Nonempty ∧ x ∉ C ∧ y ∉ C
  · obtain ⟨hg,hB,hx,hy⟩ := h
    have hzero : ∀ v ∈ C, parityAt x y v = false := fun v hv =>
      parity_away (fun e => hx (e ▸ hv)) (fun e => hy (e ▸ hv))
    have he := expose_cluster F C x y g g x y hg
      (fun v => by by_cases hv : v ∈ C <;> simp [hv, parity_self, hzero])
      (fun v => by by_cases hv : v ∈ C <;> simp [hv, hzero])
      (fun _ _ => True) (fun _ _ => True) (fun _ _ _ _ _ => Iff.rfl)
    dsimp only at he
    have heq : eventMass G Finset.univ x y
        (fun n m => clusterIn G Finset.univ {g} n m = C ∧ markedEvent G g x B n m) =
        eventMass G Finset.univ x y
          (fun n m => clusterIn G Finset.univ {g} n m = C ∧ True) := by
      apply eventMass_congr
      intro n m hn
      exact and_congr_right fun hc => iff_true_intro
        ((marked_g_iff G g x y B C n m hn hc).mpr ⟨hB,hx,hy⟩)
    rw [heq, he, eventMass_out, ite_eq_left hB, compWeightEdge_eq_Ψ_pair,
      ite_eq_left ⟨hg,hg⟩, FiniteGraph.pairDeleted, ite_eq_right (not_or_intro hx hy)]
    unfold currentZ
    ring
  · rw [eventMass_zero G x y, zero_div]
    · by_cases hb : (C ∩ B).Nonempty
      · rw [ite_eq_left hb]
        by_cases hg : g ∈ C
        · have hxy : x ∈ C ∨ y ∈ C := by
            by_contra hn
            exact h ⟨hg,hb,not_or.mp hn⟩
          rw [FiniteGraph.pairDeleted, ite_eq_left hxy, mul_zero]
        · rw [compWeightEdge_eq_Ψ_pair, ite_eq_right (fun hh => hg hh.1), zero_mul]
      · rw [ite_eq_right hb]
    · rintro n m hn ⟨hc,hm⟩
      exact h ⟨hc ▸ mem_cluster_self G Finset.univ g n m,
        (marked_g_iff G g x y B C n m hn hc).mp hm⟩

private lemma expose_source (F : FiniteGraph V) (g x y : V) (B D : Finset V) :
    let G := fgEdgeGraph F
    eventMass G Finset.univ x y
      (fun n m => clusterIn G Finset.univ {x} n m = D ∧ markedEvent G g x B n m) /
        currentZ F ^ 2 =
      compWeightEdge F x y D * twoCurrConnectProb F g D B := by
  intro G
  by_cases h : x ∈ D ∧ y ∈ D ∧ g ∉ D
  · obtain ⟨hx,hy,hg⟩ := h
    let O := edgesOut G Finset.univ D
    let Q (n m : B6Config V) := G.setsConnectedIn Finset.univ n m {g} B
    let T (n m : B6Config V) := G.setsConnectedIn O n m {g} (B \ D)
    have he := expose_inside F D x y hx hy Q T (by
      intro n m b d hconn
      constructor
      · rintro ⟨a,ha,z,hz,ha'⟩
        rw [Finset.mem_singleton.mp ha] at ha'
        obtain ⟨hzD,hc⟩ := (hconn g hg z).mp ha'
        exact ⟨g,Finset.mem_singleton_self _,z,Finset.mem_sdiff.mpr ⟨hz,hzD⟩,hc⟩
      · rintro ⟨a,ha,z,hz,ha'⟩
        rw [Finset.mem_singleton.mp ha] at ha'
        obtain ⟨hzB,hzD⟩ := Finset.mem_sdiff.mp hz
        exact ⟨g,Finset.mem_singleton_self _,z,hzB,(hconn g hg z).mpr ⟨hzD,ha'⟩⟩)
    dsimp only at he
    have heq : eventMass G Finset.univ x y
        (fun n m => clusterIn G Finset.univ {x} n m = D ∧ markedEvent G g x B n m) =
        eventMass G Finset.univ x y
          (fun n m => clusterIn G Finset.univ {x} n m = D ∧ Q n m) := by
      apply eventMass_congr
      intro n m _
      refine and_congr_right fun hc => ?_
      unfold markedEvent
      rw [hc, and_iff_right hg]
    rw [heq, he, compWeightEdge_eq_Ψ_pair, ite_eq_left ⟨hx,hy⟩, connect_as_mass F g x D B hg]
    change Ψ_pair F x y D * eventMass G O x x T / currentZ F ^ 2 =
      Ψ_pair F x y D * currentZ (F.deleteVertices D) ^ 2 / currentZ F ^ 2 *
        (eventMass G O x x T / currentZ (F.deleteVertices D) ^ 2)
    have hne := (currentZ_pos (F.deleteVertices D)).ne'
    have hne' := (currentZ_pos F).ne'
    field_simp
  · rw [eventMass_zero G x y, zero_div]
    · by_cases hxy : x ∈ D ∧ y ∈ D
      · have hg : g ∈ D := of_not_not fun hg => h ⟨hxy.1,hxy.2,hg⟩
        rw [twoCurrConnectProb, ite_eq_left hg, mul_zero]
      · rw [compWeightEdge_eq_Ψ_pair, ite_eq_right hxy, zero_mul]
    · rintro n m hn ⟨hc,hm⟩
      obtain ⟨hx,hy⟩ := sources_mem_cluster G x y n m hn hc
      exact h ⟨hx,hy,hc ▸ hm.1⟩

/-- The two exposures partition the same event of a cluster hitting B while
avoiding the sources. -/
lemma twoCurr_exposure_fubini (F : FiniteGraph V) (g x y : V) (B : Finset V) :
    (∑ C : Finset V, if (C ∩ B).Nonempty then compWeightEdge F g g C * F.pairDeleted C x y else 0) =
      ∑ D : Finset V, compWeightEdge F x y D * twoCurrConnectProb F g D B := by
  let G := fgEdgeGraph F
  trans eventMass G Finset.univ x y (markedEvent G g x B) / currentZ F ^ 2
  · rw [eventMass_partition G x y g, Finset.sum_div]
    exact Finset.sum_congr rfl fun C _ => (expose_ghost F g x y B C).symm
  · rw [eventMass_partition G x y x, Finset.sum_div]
    exact Finset.sum_congr rfl fun D _ => expose_source F g x y B D

lemma twoCurr_hit (F : FiniteGraph V) (g : V) (B : Finset V) :
    (∑ C : Finset V, if (C ∩ B).Nonempty then compWeightEdge F g g C else 0) =
      twoCurrConnectProb F g ∅ B := by
  let G := fgEdgeGraph F
  have hdel : F.deleteVertices ∅ = F := by cases F; simp [FiniteGraph.deleteVertices]
  have hout : edgesOut G Finset.univ ∅ = Finset.univ := by ext e; simp [edgesOut]
  have hconn := connect_as_mass F g g ∅ B (Finset.notMem_empty _)
  dsimp only at hconn
  rw [hout, Finset.sdiff_empty, hdel] at hconn
  rw [hconn, eventMass_partition G g g g, Finset.sum_div]
  refine Finset.sum_congr rfl fun C _ => ?_
  by_cases hCB : (C ∩ B).Nonempty
  · rw [ite_eq_left hCB, cluster_mass]
    congr 1
    apply eventMass_congr
    intro n m _
    refine ⟨fun hc => ⟨hc, ?_⟩, fun h => h.1⟩
    rw [← cluster_hits_iff, hc]
    exact hCB
  · rw [ite_eq_right hCB, eventMass_zero G g g, zero_div]
    rintro n m _ ⟨hc,hh⟩
    apply hCB
    rw [← hc, cluster_hits_iff]
    exact hh

end TwoCurrentModel
end IsingOrderedGap.AppAB6
