#include <stdio.h>
#include <string.h>
#include <stdlib.h>

/* 
   Comment ça marche ?
   - On lit un fichier avec des faits de départ + un objectif
   - On applique des règles si possible
   - Si ça bloque → on revient en arrière
*/


/* Limites du programme */
#define MAX_STR   50    // taille max d'un mot 
#define MAX_FACTS 100   // max 100 faits en même temps
#define MAX_RULES 50    // max 50 règles dans le fichier
#define MAX_DEPTH 200   // max 200 niveaux de profondeur (sécurité)


typedef char string[MAX_STR];


typedef struct {
    string nom;                    // nom de la règle
    string preconditions[MAX_FACTS];   // préconditions (ce qu'il faut avoir)
    string faitsAAjouter[MAX_FACTS];   // faits à ajouter
    string faitsASupprimer[MAX_FACTS]; // faits à supprimer
    int nombrePreconditions, nombreAjouts, nombreSuppressions; // nombre d'éléments dans chaque liste
} Regle;


/* 
   sauvegarde d'état pour le backtracking
 */
typedef struct {
    string faitsSauvegardes[MAX_FACTS]; // copie de tous les faits actuels
    int nombreFaitsSauvegardes;         // combien de faits on avait
    int prochaineRegle;                 // quelle règle essayer si on revient ici
} Etat;


/* Variables globales */
string faits[MAX_FACTS];       // les faits actuels
int nombreFaits = 0;           // combien de faits on a actuellement

string objectifs[MAX_FACTS];   // les objectifs à atteindre (lus depuis "finish:")
int nombreObjectifs = 0;       // combien d'objectifs 

Regle regles[MAX_RULES];       // toutes les règles
int nombreRegles = 0;          // combien de règles 

Etat memoire[MAX_DEPTH];       // la pile de sauvegardes (pour le backtracking)


/* 
   parseLine — lit une ligne du fichier et extrait les mots
*/
int parseLine(char source[], string cible[]) {
    int i = 0, n = 0;

    /* on saute tout jusqu'au ':' */
    while (source[i] != ':' && source[i] != '\0') i++;
    if (source[i] == '\0') return 0; // pas de ":" trouvé --> on peut pas lire la ligne

    i++; // on passe le ':'
    int j = i; // j = début du mot courant

    /* on lit caractère par caractère jusqu'à la fin de la ligne */
    while (source[i] != '\n' && source[i] != '\0') {
        if (source[i] == ',') {
            /* on vient de finir un mot --> on le copie dans cible[n] */
            int len = i - j;
            if (len < MAX_STR) {
                memcpy(cible[n], &source[j], len);
                cible[n][len] = '\0'; // fin de chaîne
                n++;
            }
            j = i + 1; // le prochain mot commence après la virgule
        }
        i++;
    }
   
    return n;
}


/* 
   hasFact  est-ce qu'on a déjà ce fait ?
*/
int hasFact(char unFait[]) {
    for (int i = 0; i < nombreFaits; i++) {
        if (strcmp(faits[i], unFait) == 0)
            return 1; // trouvé 
    }
    return 0; // pas trouvé
}


/* 
   done — vérifie si tous les objectifs sont atteints
*/
int done() {
    for (int i = 0; i < nombreObjectifs; i++) {
        int atteint = 0;
        for (int j = 0; j < nombreFaits; j++) {
            if (strcmp(objectifs[i], faits[j]) == 0) {
                atteint = 1;
                break;
            }
        }
        if (!atteint) return 0; // cet objectif n'est pas encore atteint
    }
    return 1; // tous les objectifs sont atteints !
}


/* 
   applyRule — applique une règle sur les faits
*/
void applyRule(int indexRegle) {

    /* Suppression*/
    for (int i = 0; i < regles[indexRegle].nombreSuppressions; i++) {
        for (int j = 0; j < nombreFaits; j++) {
            if (strcmp(faits[j], regles[indexRegle].faitsASupprimer[i]) == 0) {
                /* on remplace ce fait par le dernier du tableau */
                strcpy(faits[j], faits[nombreFaits - 1]);
                nombreFaits--;
                break;
            }
        }
    }

    /*Ajout des faits*/
    for (int i = 0; i < regles[indexRegle].nombreAjouts; i++) {
        /*  si le fait n'existe pas déjà on l'ajoute */
        if (!hasFact(regles[indexRegle].faitsAAjouter[i])) {
            strcpy(faits[nombreFaits], regles[indexRegle].faitsAAjouter[i]);
            nombreFaits++;
        }
    }
}


/* 
   save — sauvegarde l'état actuel (checkpoint)
*/
void save(int profondeur, int prochaineRegle) {
    memoire[profondeur].nombreFaitsSauvegardes = nombreFaits;
    memoire[profondeur].prochaineRegle = prochaineRegle; // "si on revient ici, essaie cette règle"

    /* copie de tous les faits actuels */
    for (int i = 0; i < nombreFaits; i++) {
        strcpy(memoire[profondeur].faitsSauvegardes[i], faits[i]);
    }
}


/* 
   restore — retour en arrière (backtracking)
*/
int restore(int profondeur) {
    /*  remet le nombre de faits */
    nombreFaits = memoire[profondeur].nombreFaitsSauvegardes;

    /* recopie les faits sauvegardés */
    for (int i = 0; i < nombreFaits; i++) {
        strcpy(faits[i], memoire[profondeur].faitsSauvegardes[i]);
    }

    /* retourne la prochaine règle à essayer */
    return memoire[profondeur].prochaineRegle;
}


/* 
   seenBefore — a-t-on déjà visité cet état ? (éviter les boucles infinies)
 */
int seenBefore(int profondeur) {
    /* on parcourt tous les états déjà sauvegardés */
    for (int niveauAVerifier = 0; niveauAVerifier <= profondeur; niveauAVerifier++) {

        /* si le nombre de faits est différent --> pas le même état */
        if (memoire[niveauAVerifier].nombreFaitsSauvegardes != nombreFaits) continue;

        /* vérifie que chaque fait sauvegardé est dans les faits actuels */
        int identique = 1;
        for (int i = 0; i < nombreFaits; i++) {
            int trouve = 0;
            for (int j = 0; j < nombreFaits; j++) {
                if (strcmp(memoire[niveauAVerifier].faitsSauvegardes[i], faits[j]) == 0) {
                    trouve = 1;
                    break;
                }
            }
            if (!trouve) {
                identique = 0; // un fait manque → pas le même état
                break;
            }
        }

        if (identique) return 1; // les mêmes faits trouvés → déjà vu !
    }

    return 0; // état nouveau → on peut continuer
}



int main() {

    /*  Lecture du fichier  */
    char nomFichier[50];
    printf("file? ");
    scanf("%s", nomFichier);
    
    FILE *fichier = fopen(nomFichier, "r");
    if (!fichier) {
        printf("cannot open file\n");
        return 1; //  fichier introuvable
    }

    char ligneLue[200]; // buffer pour lire une ligne

    /* on lit le fichier ligne par ligne */
    while (fgets(ligneLue, 200, fichier)) {

        if (strncmp(ligneLue, "start:", 6) == 0) {
            /*faits de départ */
            nombreFaits = parseLine(ligneLue, faits);
        }
        else if (strncmp(ligneLue, "finish:", 7) == 0) {
            /* objectifs à atteindre */
            nombreObjectifs = parseLine(ligneLue, objectifs);
        }
        else if (strncmp(ligneLue, "action:", 7) == 0) {
            string nomRegle[1];
            parseLine(ligneLue, nomRegle);
            strcpy(regles[nombreRegles].nom, nomRegle[0]); // nom de la règle

            if (fgets(ligneLue, 200, fichier)) 
                regles[nombreRegles].nombrePreconditions = parseLine(ligneLue, regles[nombreRegles].preconditions); // préconditions

            if (fgets(ligneLue, 200, fichier))
                regles[nombreRegles].nombreAjouts = parseLine(ligneLue, regles[nombreRegles].faitsAAjouter); // ajouts

            if (fgets(ligneLue, 200, fichier))
                regles[nombreRegles].nombreSuppressions = parseLine(ligneLue, regles[nombreRegles].faitsASupprimer); // suppressions

            nombreRegles++; // règle suivante
        }
    }

    fclose(fichier);

    int niveau   = 0; // profondeur actuelle (0 = départ)
    int regleActuelle = 0; // on commence depuis la règle 0

    printf("=== DEBUT ===\n");
    printf("faits initiaux: ");
    for (int k = 0; k < nombreFaits; k++)
    printf("%s ", faits[k]);
    printf("\n");
    printf("objectif: ");
    for (int k = 0; k < nombreObjectifs; k++)
    printf("%s ", objectifs[k]);
    printf("\n\n");

    while (!done()) {

        int regleTrouvee = -1; // aucune règle trouvée pour l'instant

        /* on cherche une règle applicable à partir de regleActuelle */
        for (int i = regleActuelle; i < nombreRegles ; i++) {
            int applicable = 1;

            /* on verifie si toutes les préconditions sont dans les faits pour appliquer la règle */
            for (int j = 0; j < regles[i].nombrePreconditions; j++) {
                if (!hasFact(regles[i].preconditions[j])) {
                    applicable = 0; // précondition manquante on peut pas appliquer la règle
                    break;
                }
            }

            if (applicable) {
                regleTrouvee = i; // on a trouvé une règle applicable
                break;
            }
        }

        if (regleTrouvee != -1) {
            /* si une règle applicable a été trouvée */

            /* on sauvegarde l'état actuel avant d'appliquer la règle */
            save(niveau, regleTrouvee + 1); // règle suivante si on revient a ce niveau 

            applyRule(regleTrouvee); // on modifie les faits

            /* on évite la boucle infinie */
            if (seenBefore(niveau)) {
                /* état déjà vu --> on annule et on essaie la règle suivante */
                regleActuelle = restore(niveau);
                continue;
            }

            /* affichage  */
            printf("\n--- niveau %d ---\n", niveau);
            printf("regle: %s\n", regles[regleTrouvee].nom);
            printf("faits maintenant: ");
            for (int k = 0; k < nombreFaits; k++) {
                printf("%s ", faits[k]);
            }
            printf("\n");

            niveau++;         // on descend d'un niveau
            regleActuelle = 0; // réinitialisation de regleActuelle pour ce niveau
        }
        else {
            /* si y a pas une regle applicable --> backtracking */

            if (niveau == 0) break; // Si on est au début on peut pas remonter plus on arrête 

            niveau--;                          // on remonte un niveau
            regleActuelle = restore(niveau);   // On remet les faits qui sont avant et essayer une autre règle
        }

        /* sécurité */
        if (niveau >= MAX_DEPTH) {
            printf("trop profond,stop\n");
            break;
        }
    }

    /*Résultat final*/
    if (done())
        printf("\nOK\n");    // tous les objectifs atteints
    else
        printf("\nFAILED\n"); // impossible d'atteindre les objectifs

    return 0;
}