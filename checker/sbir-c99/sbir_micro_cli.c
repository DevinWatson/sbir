#define _CRT_SECURE_NO_WARNINGS
#include "sbir_micro.h"

#include <stdio.h>

#define SBIR_MAX_FILE_BYTES (16u * 1024u * 1024u)

static uint8_t          g_file_buf[SBIR_MAX_FILE_BYTES];
static sbir_workspace_t g_ws;

static void print_json_escaped_path(const char *p) {
    for (; *p != '\0'; ++p) {
        if (*p == '\\') {
            putchar('/');
        } else if (*p == '"') {
            fputs("\\\"", stdout);
        } else {
            putchar((unsigned char)*p);
        }
    }
}

static void print_hex32(const uint8_t h[32]) {
    static const char HEX[17] = "0123456789abcdef";
    size_t i;
    for (i = 0u; i < 32u; ++i) {
        putchar(HEX[(h[i] >> 4u) & 0x0Fu]);
        putchar(HEX[h[i] & 0x0Fu]);
    }
}

int main(int argc, char **argv) {
    FILE *fp;
    size_t total = 0u;
    size_t n;
    sbir_result_t res;

    if (argc != 2) {
        fprintf(stderr, "Usage: sbir_micro <file.sbir>\n");
        return 2;
    }

    fp = fopen(argv[1], "rb");
    if (!fp) {
        fprintf(stderr, "Cannot open %s\n", argv[1]);
        return 1;
    }

    while (total < SBIR_MAX_FILE_BYTES) {
        n = fread(g_file_buf + total, 1u, SBIR_MAX_FILE_BYTES - total, fp);
        if (n == 0u) break;
        total += n;
    }
    if (ferror(fp)) {
        fclose(fp);
        return 1;
    }
    if (!feof(fp)) {
        int extra = fgetc(fp);
        if (extra != EOF) {
            fclose(fp);
            printf("{\"file\":\"");
            print_json_escaped_path(argv[1]);
            printf("\",\"verdict\":2,\"merkle\":\"");
            {
                uint8_t zero[32];
                size_t i;
                for (i = 0u; i < 32u; ++i) zero[i] = 0u;
                print_hex32(zero);
            }
            printf("\"}\n");
            return 2;
        }
    }
    fclose(fp);

    sbir_check_buffer(g_file_buf, total, &g_ws, &res);

    printf("{\"file\":\"");
    print_json_escaped_path(argv[1]);
    printf("\",\"verdict\":%d,\"merkle\":\"", (int)res.verdict);
    print_hex32(res.merkle_root);
    printf("\"}\n");

    return (int)res.verdict;
}
